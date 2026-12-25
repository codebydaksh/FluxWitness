import FloatLibWorkspace.StoredDiffusivityMinimal
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.MulDiv
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Semantics
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Subtraction
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SqrtSemantics
import FloatLib.Floats.Formats.IEEE754.Native.AddSub
import Mathlib.Tactic.Linarith

/-! Each native `Float` operation, decoded to a real number, is the exact operation followed by
one binary64 rounding. Finiteness of the result is proved from a size bound on the exact value.
It is not assumed. -/

set_option autoImplicit false

namespace FluxWitnessP2
open FloatLib FloatLib.Floats.Formats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.FloatFormat
open FluxWitnessR1 (asLib binary64_isIEEE)
open Float.Model.UnpackedFloat

/-- The real number stored in a native double. -/
noncomputable def dec (f : Float) : ℝ := Model.toReal (asLib f)

/-- The double is neither infinite nor NaN. -/
def Fin64 (f : Float) : Prop := Model.isFinite (asLib f) = true

/-- One binary64 rounding, to nearest, ties to even. -/
noncomputable abbrev R (x : ℝ) : ℝ := Model.roundAt binary64 x

theorem million_lt_bpow :
    (1000000 : ℝ) < Flocq.bpow Numerics.binaryRadix
      (Int.ofNat (FloatFormat.ieeeMaxNormalExponent binary64)) := by
  have h : (Flocq.bpow Numerics.binaryRadix 20 : ℝ) ≤ Flocq.bpow Numerics.binaryRadix
      (Int.ofNat (FloatFormat.ieeeMaxNormalExponent binary64)) :=
    (Flocq.bpow_le_bpow_iff Numerics.binaryRadix _ _).mpr (by decide)
  have h20 : (Flocq.bpow Numerics.binaryRadix 20 : ℝ) = (2 : ℝ) ^ (20 : ℤ) := rfl
  rw [h20] at h
  norm_num at h ⊢
  linarith

theorem million_le_max : (1000000 : ℝ) ≤ Model.toReal (Model.posMaxFinite binary64) := by
  have h := Model.abs_signed_mul_bpow_le_toReal_posMaxFinite
    binary64 false 1000000 0 (by decide) (by decide)
  simpa [Model.bpow_zero] using h

theorem add_ok (a b : Float) (ha : Fin64 a) (hb : Fin64 b) (h : |dec a + dec b| ≤ 1000000) :
    Fin64 (a + b) ∧ dec (a + b) = R (dec a + dec b) := by
  have hbr : asLib (a + b) = Model.add (asLib a) (asLib b) := by
    rw [Model.add_eq_ofModel_add_of_isFinite binary64_isIEEE _ _
      ((Model.isFinite_toModel binary64_isIEEE _).trans ha)
      ((Model.isFinite_toModel binary64_isIEEE _).trans hb)]
    rfl
  have hf : Model.isFinite (Model.add (asLib a) (asLib b)) = true :=
    Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite _ _ binary64_isIEEE ha hb
      (le_trans h million_le_max)
  unfold Fin64 dec
  rw [hbr]
  exact ⟨hf, Model.toReal_add_eq_roundAt _ _ binary64_isIEEE ha hb hf⟩

theorem sub_ok (a b : Float) (ha : Fin64 a) (hb : Fin64 b) (h : |dec a - dec b| ≤ 1000000) :
    Fin64 (a - b) ∧ dec (a - b) = R (dec a - dec b) := by
  -- subtraction is addition of the exact negation, both in Lean's model and in FloatLib
  have hb' : Model.isFinite (asLib b) = true := hb
  have hnb : Model.isFinite (Model.neg (asLib b)) = true := by simpa using hb'
  have hbr : asLib (a - b) = Model.add (asLib a) (Model.neg (asLib b)) := by
    rw [Model.add_eq_ofModel_add_of_isFinite binary64_isIEEE _ _
      ((Model.isFinite_toModel binary64_isIEEE _).trans ha)
      ((Model.isFinite_toModel binary64_isIEEE _).trans hnb),
      Model.toModel_neg_of_isFinite binary64_isIEEE _
        ((Model.isFinite_toModel binary64_isIEEE _).trans hb),
      ← Model.unpacked_sub_eq_add_neg]
    rfl
  have hneg : Model.toReal (Model.neg (asLib b)) = -Model.toReal (asLib b) :=
    Model.toReal_neg _ hb
  have hf : Model.isFinite (Model.add (asLib a) (Model.neg (asLib b))) = true := by
    refine Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite _ _ binary64_isIEEE ha hnb ?_
    rw [hneg, ← sub_eq_add_neg]
    exact le_trans h million_le_max
  unfold Fin64 dec
  rw [hbr]
  refine ⟨hf, ?_⟩
  rw [Model.toReal_add_eq_roundAt _ _ binary64_isIEEE ha hnb hf, hneg, ← sub_eq_add_neg]

theorem bridge_mul (a b : Float) :
    asLib (a * b) = Model.ofModel binary64
      (Float.Model.UnpackedFloat.mul (FloatFormat.toModel binary64)
        (Model.toModel (asLib a)) (Model.toModel (asLib b))) := rfl

/-- Decoded absolute value of a nonzero finite unpacked number. -/
theorem abs_unpacked (s : Sign) (m : Nat) (e : Int) (hm : 0 < m) :
    |Model.unpackedToReal (.finite s m e hm)| = (m : ℝ) * Flocq.bpow Numerics.binaryRadix e := by
  have hp : (0 : ℝ) ≤ (m : ℝ) * Flocq.bpow Numerics.binaryRadix e :=
    mul_nonneg (Nat.cast_nonneg m) (Flocq.bpow.pos Numerics.binaryRadix e).le
  rw [Model.unpackedToReal_finite]
  cases s <;> simp [Model.modelSignBit, abs_of_nonneg hp]

theorem mul_finite (x y : Model binary64) (hx : Model.isFinite x = true)
    (hy : Model.isFinite y = true) (h : |Model.toReal x * Model.toReal y| ≤ 1000000) :
    Model.isFinite (Model.ofModel binary64
      (Float.Model.UnpackedFloat.mul (FloatFormat.toModel binary64)
        (Model.toModel x) (Model.toModel y))) = true := by
  rw [Model.toReal_eq_unpackedToReal_toModel binary64_isIEEE x,
    Model.toReal_eq_unpackedToReal_toModel binary64_isIEEE y] at h
  rw [← Model.isFinite_toModel binary64_isIEEE] at hx hy
  obtain ⟨ux, hux⟩ : ∃ u, Model.toModel x = u := ⟨_, rfl⟩
  obtain ⟨uy, huy⟩ : ∃ u, Model.toModel y = u := ⟨_, rfl⟩
  rw [hux, huy] at h
  rw [hux] at hx
  rw [huy] at hy
  rw [hux, huy]
  cases ux with
  | notANumber => simp [Float.Model.UnpackedFloat.isFinite] at hx
  | infinity _ => simp [Float.Model.UnpackedFloat.isFinite] at hx
  | zero s =>
    cases uy with
    | notANumber => simp [Float.Model.UnpackedFloat.isFinite] at hy
    | infinity _ => simp [Float.Model.UnpackedFloat.isFinite] at hy
    | zero t => exact Model.isFinite_ofModel_zero binary64 binary64_isIEEE _
    | finite t m e hm => exact Model.isFinite_ofModel_zero binary64 binary64_isIEEE _
  | finite s m e hm =>
    cases uy with
    | notANumber => simp [Float.Model.UnpackedFloat.isFinite] at hy
    | infinity _ => simp [Float.Model.UnpackedFloat.isFinite] at hy
    | zero t => exact Model.isFinite_ofModel_zero binary64 binary64_isIEEE _
    | finite t n f hn =>
      rw [abs_mul, abs_unpacked, abs_unpacked] at h
      refine Model.isFinite_ofModel_roundWithAccuracy_of_lt_bpow binary64 binary64_isIEEE
        (s * t) (m * n) (e + f) .exact ((m * n : Nat) : ℝ) (Nat.mul_pos hm hn).ne'
        (by simp [Model.accuracyRepresents])
        (Model.add_le_targetExponent_totalExponent_mul _ hm hn
          (Model.le_targetExponent_totalExponent_of_toModel_eq_finite x hux)
          (Model.le_targetExponent_totalExponent_of_toModel_eq_finite y huy)) ?_
      refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt h million_lt_bpow)
      rw [Flocq.bpow.add_exp]
      push_cast
      ring

theorem mul_ok (a b : Float) (ha : Fin64 a) (hb : Fin64 b) (h : |dec a * dec b| ≤ 1000000) :
    Fin64 (a * b) ∧ dec (a * b) = R (dec a * dec b) := by
  have hf := mul_finite (asLib a) (asLib b) ha hb h
  unfold Fin64 dec
  rw [bridge_mul]
  exact ⟨hf, Model.toReal_ofModel_mul_toModel_eq_roundAt binary64_isIEEE _ _ hf⟩

/-- A provisional quotient of zero rounds to a signed zero or to the smallest subnormal,
so the packed result is finite. -/
theorem zero_mantissa_finite (s : Sign) (e : Int) (acc : Accuracy) (value : ℝ)
    (hacc : Model.accuracyRepresents 0 acc value)
    (hle : e ≤ (FloatFormat.toModel binary64).targetExponent (Float.Model.totalExponent 0 e)) :
    Model.isFinite (Model.ofModel binary64
      (Float.Model.UnpackedFloat.roundWithAccuracy (FloatFormat.toModel binary64) s 0 e acc))
      = true := by
  have hfloor : e ≤ FloatFormat.ieeeMinSubnormalExponent binary64 := by
    rw [← Model.toModel_minExponent]
    exact ((Model.le_targetExponent_totalExponent_iff _ 0 e).mp hle).resolve_right
      (Nat.not_le.mpr (Nat.two_pow_pos _))
  have htarget : (FloatFormat.toModel binary64).targetExponent (Float.Model.totalExponent 0 e) =
      FloatFormat.ieeeMinSubnormalExponent binary64 := by
    apply Model.targetExponent_eq_minSubnormal_of_lt_minNormal
    have h1 : FloatFormat.ieeeMinSubnormalExponent binary64 = -1074 := by decide
    have h2 : FloatFormat.ieeeMinNormalExponent binary64 = -1022 := by decide
    rw [h1] at hfloor
    rw [h2]
    simp only [Nat.log2_zero, Nat.cast_zero]
    omega
  obtain ⟨n, hn⟩ : ∃ n : Nat, n = (Float.Model.UnpackedFloat.shiftToTargetExponent
      (FloatFormat.toModel binary64) 0 e acc).1.roundedMantissa := ⟨_, rfl⟩
  have hnear := Model.roundedMantissa_shiftToTargetExponent_eq_nearestEven
    binary64 0 e acc value hacc hle
  rw [← hn, htarget] at hnear
  have hvalue := (Model.accuracyRepresents_bounds hacc).2
  have hunit : Flocq.bpow Numerics.binaryRadix
      (e - FloatFormat.ieeeMinSubnormalExponent binary64) ≤ 1 := by
    have h := (Flocq.bpow_le_bpow_iff Numerics.binaryRadix
      (e - FloatFormat.ieeeMinSubnormalExponent binary64) 0).mpr (by omega)
    simpa [Flocq.bpow] using h
  have hpos := Flocq.bpow.pos Numerics.binaryRadix
    (e - FloatFormat.ieeeMinSubnormalExponent binary64)
  have hscaled : value * Flocq.bpow Numerics.binaryRadix
      (e - FloatFormat.ieeeMinSubnormalExponent binary64) ≤ ((1 : Nat) : ℝ) := by
    have hv1 : value ≤ 1 := by simpa using hvalue.le
    rw [Nat.cast_one]
    nlinarith
  have hn1 : n ≤ 1 :=
    Int.ofNat_le.mp (hnear.trans_le (Model.nearestEven_le_natCast_of_le hscaled))
  rw [Model.roundWithAccuracy_eq_finishRoundedMantissa,
    Model.shiftToTargetExponent_eq_of_le_targetExponent binary64 0 e acc hle]
  rw [Model.shiftToTargetExponent_eq_of_le_targetExponent binary64 0 e acc hle] at hn
  dsimp only at hn ⊢
  rw [← hn, htarget]
  by_cases h0 : n = 0
  · rw [h0, Model.finishRoundedMantissa_zero]
    exact Model.isFinite_ofModel_zero binary64 binary64_isIEEE _
  · have h1 : n = 1 := by omega
    rw [Model.finishRoundedMantissa_at_minSubnormal binary64 s n h0
      (h1.trans_le (by decide))]
    exact Model.isFinite_ofModel_finite_of_noOverflow binary64 binary64_isIEEE s n _ h0
      (by decide)

/-- Real value of a certified integer quotient. -/
theorem quotient_represents (num den : Nat) (hden : 0 < den) :
    Model.accuracyRepresents (num / den) (accuracyOfFraction (num % den) den)
      ((num : ℝ) / den) :=
  Model.accuracyRepresents_accuracyOfFraction num den hden.ne'

theorem div_finite (x y : Model binary64) (hx : Model.isFinite x = true)
    (hy : Model.isFinite y = true) (hy0 : Model.toReal y ≠ 0)
    (h : |Model.toReal x / Model.toReal y| ≤ 1000000) :
    Model.isFinite (Model.ofModel binary64
      (Float.Model.UnpackedFloat.div (FloatFormat.toModel binary64)
        (Model.toModel x) (Model.toModel y))) = true := by
  rw [Model.toReal_eq_unpackedToReal_toModel binary64_isIEEE x,
    Model.toReal_eq_unpackedToReal_toModel binary64_isIEEE y] at h
  rw [Model.toReal_eq_unpackedToReal_toModel binary64_isIEEE y] at hy0
  rw [← Model.isFinite_toModel binary64_isIEEE] at hx hy
  obtain ⟨ux, hux⟩ : ∃ u, Model.toModel x = u := ⟨_, rfl⟩
  obtain ⟨uy, huy⟩ : ∃ u, Model.toModel y = u := ⟨_, rfl⟩
  rw [hux, huy] at h
  rw [huy] at hy0
  rw [hux] at hx
  rw [huy] at hy
  rw [hux, huy]
  cases uy with
  | notANumber => simp [Float.Model.UnpackedFloat.isFinite] at hy
  | infinity _ => simp [Float.Model.UnpackedFloat.isFinite] at hy
  | zero _ => simp at hy0
  | finite t m₂ e₂ hm₂ =>
    cases ux with
    | notANumber => simp [Float.Model.UnpackedFloat.isFinite] at hx
    | infinity _ => simp [Float.Model.UnpackedFloat.isFinite] at hx
    | zero s => exact Model.isFinite_ofModel_zero binary64 binary64_isIEEE _
    | finite s m₁ e₁ hm₁ =>
      rw [abs_div, abs_unpacked, abs_unpacked] at h
      have hle := Model.divCore_exponent_le_targetExponent
        (FloatFormat.toModel binary64) e₁ e₂ hm₁ hm₂
      obtain ⟨tgt, htgt⟩ : ∃ tgt : Int, tgt = min (e₁ - e₂)
          ((FloatFormat.toModel binary64).targetExponent
            (Float.Model.totalExponent m₁ e₁ - Float.Model.totalExponent m₂ e₂)) := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k : Nat, k = (e₁ - e₂ - tgt).toNat := ⟨_, rfl⟩
      have hcore : Float.Model.UnpackedFloat.divCore (FloatFormat.toModel binary64) m₁ e₁ m₂ e₂ =
          ((m₁ <<< k) / m₂, tgt, accuracyOfFraction ((m₁ <<< k) % m₂) m₂) := by
        rw [hk, htgt]
        rfl
      rw [hcore] at hle
      dsimp only at hle
      have hrep := quotient_represents (m₁ <<< k) m₂ hm₂
      change Model.isFinite (Model.ofModel binary64
        (Float.Model.UnpackedFloat.roundWithAccuracy (FloatFormat.toModel binary64) (s / t)
          (Float.Model.UnpackedFloat.divCore (FloatFormat.toModel binary64) m₁ e₁ m₂ e₂).1
          (Float.Model.UnpackedFloat.divCore (FloatFormat.toModel binary64) m₁ e₁ m₂ e₂).2.1
          (Float.Model.UnpackedFloat.divCore
            (FloatFormat.toModel binary64) m₁ e₁ m₂ e₂).2.2)) = true
      rw [hcore]
      dsimp only
      by_cases hq : (m₁ <<< k) / m₂ = 0
      · rw [hq] at hle hrep ⊢
        exact zero_mantissa_finite _ _ _ _ hrep hle
      · refine Model.isFinite_ofModel_roundWithAccuracy_of_lt_bpow binary64 binary64_isIEEE
          (s / t) _ tgt _ _ hq hrep hle ?_
        refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt h million_lt_bpow)
        have hshift : (k : Int) = e₁ - e₂ - tgt := by
          have hmin : tgt ≤ e₁ - e₂ := by
            rw [htgt]
            exact min_le_left _ _
          rw [hk]
          exact Int.toNat_of_nonneg (by omega)
        have hnum : ((m₁ <<< k : Nat) : ℝ) =
            (m₁ : ℝ) * Flocq.bpow Numerics.binaryRadix (k : Int) := by
          rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow]
          simp [Flocq.bpow, Numerics.binaryRadix, Numerics.Radix.toReal]
        have hb₂ : Flocq.bpow Numerics.binaryRadix e₂ ≠ 0 := Flocq.bpow.ne_zero _ _
        have hm₂' : (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm₂.ne'
        rw [hnum, div_mul_eq_mul_div, mul_assoc, ← Flocq.bpow.add_exp,
          show (k : Int) + tgt = e₁ - e₂ by omega, Flocq.bpow.sub_exp]
        field_simp

theorem div_ok (a b : Float) (ha : Fin64 a) (hb : Fin64 b) (hb0 : dec b ≠ 0)
    (h : |dec a / dec b| ≤ 1000000) :
    Fin64 (a / b) ∧ dec (a / b) = R (dec a / dec b) := by
  have hf := div_finite (asLib a) (asLib b) ha hb hb0 h
  have hf' : Model.isFinite (asLib (a / b)) = true := by
    rw [FluxWitnessR1.bridge_direct_div]
    exact hf
  exact ⟨hf', FluxWitnessR1.native_div_rounding a b hb hf'⟩

end FluxWitnessP2
