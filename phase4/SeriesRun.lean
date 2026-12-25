import SeriesBound
import BenchmarkWaves

/-! A concrete run with infinitely many waves and no hypotheses.

The starting profile is `Σ (1/2)^m cos(m θ)` over all `m = 0, 1, 2, …`, with `θ = π x / 6` on an
interval of length 6. Its closed form is `(4 - 2 cos θ) / (5 - 4 cos θ)`.

Same program, grid and timesteps as Phase 2: 400 cells and 223 steps. The Lean kernel checks the
400 stored starting values against the closed form, using the rotation in scaled integers. -/

set_option autoImplicit false
set_option exponentiation.threshold 400

namespace FluxWitnessP4
open heat_1d.FiniteGrid heat_grid_bridge heat_reference FluxWitnessP3 FluxWitness400
open FluxWitnessP2 (dec Fin64 orbit scaled60 orbit_error)
open FluxWitnessR1 (asLib)

/-- The 400 starting values, as bit patterns. -/
def seriesBits : Array UInt64 := #[
  4611685810080581420,4611684143787935830,4611680813770217863,4611675825152700179,4611669185598678148,
  4611660905280130957,4611650996838929716,4611639475338867737,4611626358208850989,4611611665177645813,
  4611595418200635581,4611577641379087664,4611558360872476251,4611537604804444974,4611515403163025526,
  4611491787695754431,4611466791800349615,4611440450411621481,4611412799885299910,4611383877879459024,
  4611353723234216027,4611322375850369202,4611289876567623575,4611256267043031249,4611221589630247487,
  4611185887260173694,4611149203323525089,4611111581555824576,4611073065925285684,4611033700524006939,
  4610993529462858215,4610952596770397038,4610910946296109816,4610868621618230229,4610825665956344706,
  4610782122088953633,4610738032276116884,4610693438187273795,4610648380834291099,4610602900509757765,
  4610557036730513341,4610510828186366457,4610464312693932593,4610417527155495284,4610370507522772452,
  4610323288765449682,4610275904844324873,4610228388688893768,4610180772179193297,4610133086131709436,
  4610085360289148123,4610037623313861771,4609989902784719745,4609942225197208789,4609894615966548681,
  4609847099433609110,4609799698873415869,4609752436506037726,4609705333509649687,4609658410035573605,
  4609611685225103142,4609565177227926796,4609518903221969961,4609472879434484695,4609427121164223884,
  4609381642804544785,4609336457867295349,4609291579007345250,4609247018047632061,4609202786004601510,
  4609158893113929074,4609115348856418449,4609072161983980385,4609029340545603219,4608986891913233948,
  4608944822807495945,4608903139323176365,4608861846954422960,4608820950619596300,4608780454685729414,
  4608740362992552522,4608700678876045834,4608661405191488414,4608622544335975757,4608584098270383095,
  4608546068540755468,4608508456299109369,4608471262323634179,4608434487038284826,4608398130531759951,
  4608362192575862563,4608326672643242520,4608291569924522394,4608256883344810183,4608222611579604129,
  4608188753070096443,4608155306037884103,4608122268499096129,4608089638277947785,4608057413019733058,
  4608025590203267567,4607994167152794677,4607963141049368174,4607932508941725248,4607902267756663920,
  4607872414308939260,4607842945310692963,4607813857380430914,4607785147051563446,4607756810780522972,
  4607728844954473585,4607701245898627136,4607674009883180140,4607647133129885640,4607620611818273996,
  4607594442091536272,4607568620062083634,4607543141816795922,4607518003421972185,4607493200927995721,
  4607468730373725787,4607444587790627823,4607420769206653705,4607397270649883165,4607374088151937196,
  4607351217751173891,4607328655495676831,4607306397446045768,4607284439677999031,4607262778284796722,
  4607241409379493439,4607220329097028946,4607199533596164858,4607175619322532842,4607135144607978100,
  4607095216729492479,4607055828228279538,4607016971708456441,4606978639839384655,4606940825357788950,
  4606903521069676199,4606866719852065019,4606830414654536746,4606794598500617813,4606759264489003098,
  4606724405794629397,4606690015669607739,4606656087444022854,4606622614526607703,4606589590405300617,
  4606557008647692195,4606524862901368812,4606493146894159193,4606461854434290241,4606430979410457962,
  4606400515791819047,4606370457627908399,4606340799048487605,4606311534263329103,4606282657561940546,
  4606254163313233633,4606226045965141438,4606198300044188074,4606170920155014300,4606143900979862507,
  4606117237278024302,4606090923885253769,4606064955713149286,4606039327748506624,4606014035052645905,
  4605989072760714850,4605964436080970604,4605940120294042283,4605916120752176302,4605892432878466356,
  4605869052166069885,4605845974177412701,4605823194543383347,4605800708962518715,4605778513200182278,
  4605756603087736281,4605734974521709100,4605713623462958914,4605692545935834784,4605671738027336120,
  4605651195886271480,4605630915722417589,4605610893805679359,4605591126465251703,4605571610088783818,
  4605552341121546600,4605533316065603803,4605514531478987478,4605495983974878241,4605477670220790812,
  4605459586937765289,4605441730899564544,4605424098931878116,4605406687911532933,4605389494765711173,
  4605372516471175537,4605355750053502191,4605339192586321593,4605322841190567427,4605306693033733793,
  4605290745329140847,4605274995335209005,4605259440354741842,4605244077734217795,4605228904863090750,
  4605213919173099585,4605199118137586743,4605184499270825855,4605170060127358479,4605155798301339940,
  4605141711425894315,4605127797172478549,4605114053250255685,4605100477405477217,4605087067420874512,
  4605073821115059290,4605060736341933114,4605047810990105845,4605035042982323013,4605022430274902042,
  4605009970857177278,4604997662750953738,4604985504009969526,4604973492719366832,4604961626995171431,
  4604949904983780624,4604938324861459502,4604926884833845488,4604915583135461025,4604904418029234363,
  4604893387806028311,4604882490784176898,4604871725309029816,4604861089752504575,4604850582512646245,
  4604840202013194722,4604829946703159380,4604819815056401040,4604809805571221145,4604799916769958036,
  4604790147198590238,4604780495426346654,4604770960045323562,4604761539670108319,4604752232937409676,
  4604743038505694597,4604733955054831491,4604724981285739758,4604716115920045539,4604707357699743600,
  4604698705386865224,4604690157763152035,4604681713629735655,4604673371806823098,4604665131133387811,
  4604656990466866266,4604648948682860020,4604641004674843142,4604633157353874934,4604625405648317840,
  4604617748503560469,4604610184881745643,4604602713761503384,4604595334137688761,4604588045021124502,
  4604580845438348313,4604573734431364800,4604566711057401925,4604559774388671927,4604552923512136613,
  4604546157529276958,4604539475555866937,4604532876721751510,4604526360170628690,4604519925059835632,
  4604513570560138658,4604507295855527162,4604501100143011322,4604494982632423549,4604488942546223621,
  4604482979119307416,4604477091598819206,4604471279243967429,4604465541325843890,4604459877127246324,
  4604454285942504270,4604448767077308192,4604443319848541789,4604437943584117444,4604432637622814754,
  4604427401314122086,4604422234018081109,4604417135105134246,4604412103955975001,4604407139961401103,
  4604402242522170432,4604397411048859657,4604392644961725560,4604387943690568991,4604383306674601403,
  4604378733362313933,4604374223211348977,4604369775688374225,4604365390268959101,4604361066437453580,
  4604356803686869331,4604352601518763157,4604348459443122683,4604344376978254260,4604340353650673046,
  4604336388994995225,4604332482553832337,4604328633877687671,4604324842524854694,4604321108061317488,
  4604317430060653150,4604313808103936126,4604310241779644456,4604306730683567890,4604303274418717846,
  4604299872595239182,4604296524830323758,4604293230748125743,4604289989979678663,4604286802162814140,
  4604283666942082314,4604280583968673902,4604277552900343895,4604274573401336839,4604271645142313697,
  4604268767800280259,4604265941058517078,4604263164606510907,4604260438139887626,4604257761360346614,
  4604255133975596574,4604252555699292765,4604250026250975633,4604247545356010825,4604245112745530553,
  4604242728156376301,4604240391331042850,4604238102017623611,4604235859969757233,4604233664946575488,
  4604231516712652401,4604229415037954619,4604227359697792993,4604225350472775370,4604223387148760567,
  4604221469516813523,4604219597373161607,4604217770519152074,4604215988761210648,4604214251910801234,
  4604212559784386719,4604210912203390883,4604209308994161382,4604207749987933803,4604206235020796776,
  4604204763933658137,4604203336572212120,4604201952786907586,4604200612432917255,4604199315370107957,
  4604198061463011873,4604196850580798764,4604195682597249183,4604194557390728655,4604193474844162822,
  4604192434845013539,4604191437285255925,4604190482061356346,4604189569074251336,4604188698229327448,
  4604187869436402017,4604187082609704847,4604186337667860799,4604185634533873290,4604184973135108684,
  4604184353403281581,4604183775274440991,4604183238688957396,4604182743591510692,4604182289931079008,
  4604181877660928394,4604181506738603388,4604181177125918440,4604180888788950211,4604180641698030726,
  4604180435827741392,4604180271156907869,4604180147668595807,4604180065350107427,4604180024192978965]

def seriesStart : Array Float := seriesBits.map Float.ofBits

/-- Integer form of `|value - (4 - 2c)/(5 - 4c)| ≤ 4 * 10⁻¹⁶`, with `c` from the rotation. -/
def seriesCheck (i : Fin 400) : Bool :=
  match scaled60 (asLib (seriesStart.getD i.val 0)) with
  | some n =>
    let o := (orbit i.val).1
    decide (0 < 5 * 2^100 - 4 * o ∧
      |n * (5 * 2^100 - 4 * o) - 2^60 * (4 * 2^100 - 2 * o)| * 10^16 ≤
        4 * 2^60 * (5 * 2^100 - 4 * o))
  | none => false

theorem series_all : ∀ i : Fin 400, seriesCheck i = true := by decide +kernel

theorem seriesStart_size : seriesStart.size = 400 := by decide +kernel

theorem seriesStart_finite : AllFinite 400 seriesStart := by
  unfold AllFinite Fin64
  decide +kernel

/-- The infinite sum in closed form. -/
theorem series_closed (θ : ℝ) :
    HasSum (fun m : ℕ => (1/2 : ℝ)^m * Real.cos (m * θ))
      ((4 - 2 * Real.cos θ) / (5 - 4 * Real.cos θ)) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = Complex.exp (θ * Complex.I) / 2 := ⟨_, rfl⟩
  have hn : ‖z‖ < 1 := by
    rw [hz, norm_div, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h := Complex.hasSum_re (hasSum_geometric_of_norm_lt_one hn)
  have e1 (m : ℕ) : (z ^ m).re = (1/2 : ℝ)^m * Real.cos (m * θ) := by
    rw [hz, div_pow, ← Complex.exp_nat_mul,
      show (m : ℂ) * (θ * Complex.I) = ((m * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.exp (((m * θ : ℝ) : ℂ) * Complex.I) / 2 ^ m =
        (((1/2 : ℝ)^m : ℝ) : ℂ) * Complex.exp (((m * θ : ℝ) : ℂ) * Complex.I) by
          push_cast
          rw [div_pow, one_pow]
          ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hc := Real.cos_le_one θ
  have hs := Real.sin_sq_add_cos_sq θ
  have zre : z.re = Real.cos θ / 2 := by
    have := e1 1
    simpa [div_eq_inv_mul] using this
  have zim : z.im = Real.sin θ / 2 := by
    have h2 : z = ((1/2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
      rw [hz]
      push_cast
      ring
    rw [h2, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    ring
  have e2 : ((1 - z)⁻¹).re = (4 - 2 * Real.cos θ) / (5 - 4 * Real.cos θ) := by
    rw [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, zre, zim,
      Complex.one_re, Complex.one_im]
    have h1 : (1 - Real.cos θ / 2) * (1 - Real.cos θ / 2) +
        (0 - Real.sin θ / 2) * (0 - Real.sin θ / 2) = (5 - 4 * Real.cos θ) / 4 := by
      nlinarith
    rw [h1]
    have h3 : 5 - 4 * Real.cos θ ≠ 0 := by linarith
    field_simp
    ring
  rw [e2] at h
  simpa only [e1] using h

theorem half_summable : Summable fun m : ℕ => |(1/2 : ℝ)^m| := by
  simpa [abs_pow] using summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

/-- The closed form changes by at most `7 δ` when `c` changes by `δ`. -/
theorem closed_close (c e δ : ℝ) (hc : |c| ≤ 1) (hd : |c - e| ≤ δ) (hδ : δ ≤ 1/100) :
    |(4 - 2*c)/(5 - 4*c) - (4 - 2*e)/(5 - 4*e)| ≤ 7 * δ := by
  obtain ⟨c1, c2⟩ := abs_le.mp hc
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  have p1 : 1 ≤ 5 - 4*c := by linarith
  have p2 : 96/100 ≤ 5 - 4*e := by linarith
  have e1 : (4 - 2*c)/(5 - 4*c) - (4 - 2*e)/(5 - 4*e) =
      6 * (c - e) / ((5 - 4*c) * (5 - 4*e)) := by
    have h1 : 5 - 4*c ≠ 0 := by linarith
    have h2 : 5 - 4*e ≠ 0 := by linarith
    field_simp
    ring
  have p3 : 96/100 ≤ (5 - 4*c) * (5 - 4*e) := by nlinarith
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans hd
  rw [e1, abs_div, abs_of_pos (by linarith : (0:ℝ) < (5 - 4*c) * (5 - 4*e)),
    div_le_iff₀ (by linarith), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  nlinarith

/-- The stored values are within `10⁻¹⁵` of the infinite sum. -/
theorem seriesStart_close (i : Fin 400) :
    |val seriesStart i - cosineSeries (fun m => (1/2)^m) (1/100) 6 (cell (6/(400 : Nat)) i) 0| ≤
      1/10^15 := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.pi * (2 * (i.val : ℝ) + 1) / 800 := ⟨_, rfl⟩
  have hprof : cosineSeries (fun m => (1/2)^m) (1/100) 6 (cell (6/(400 : Nat)) i) 0 =
      (4 - 2 * Real.cos θ) / (5 - 4 * Real.cos θ) := by
    rw [cosineSeries_initial, ← (series_closed θ).tsum_eq]
    refine tsum_congr fun m => ?_
    congr 2
    rw [hθ]
    unfold waveK cell
    push_cast
    ring
  rw [hprof]
  have hc := series_all i
  unfold seriesCheck at hc
  split at hc
  · rename_i n hn
    obtain ⟨hpos, hc'⟩ := of_decide_eq_true hc
    have hval : val seriesStart i = (n:ℝ) / 2^60 := FluxWitnessP2.scaled60_spec _ n hn
    rw [hval]
    obtain ⟨o, ho⟩ : ∃ o : Int, o = (orbit i.val).1 := ⟨_, rfl⟩
    rw [← ho] at hc' hpos
    have hpos' : (0:ℝ) < 5 * 2^100 - 4 * (o:ℝ) := by exact_mod_cast hpos
    have hcast : |(n:ℝ) * (5 * 2^100 - 4 * (o:ℝ)) - 2^60 * (4 * 2^100 - 2 * (o:ℝ))| * 10^16 ≤
        4 * 2^60 * (5 * 2^100 - 4 * (o:ℝ)) := by exact_mod_cast hc'
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = (o:ℝ) / 2^100 := ⟨_, rfl⟩
    have h1 : |(n:ℝ)/2^60 - (4 - 2*e)/(5 - 4*e)| ≤ 4/10^16 := by
      have e0 : (4 - 2*e)/(5 - 4*e) = (4 * 2^100 - 2 * (o:ℝ)) / (5 * 2^100 - 4 * (o:ℝ)) := by
        rw [he]
        have h2 : (5 - 4 * ((o:ℝ) / 2^100)) = (5 * 2^100 - 4 * (o:ℝ)) / 2^100 := by field_simp
        have h3 : (4 - 2 * ((o:ℝ) / 2^100)) = (4 * 2^100 - 2 * (o:ℝ)) / 2^100 := by field_simp
        rw [h2, h3, div_div_div_cancel_right₀ (by positivity)]
      have e1 : (n:ℝ)/2^60 - (4 * 2^100 - 2 * (o:ℝ)) / (5 * 2^100 - 4 * (o:ℝ)) =
          ((n:ℝ) * (5 * 2^100 - 4 * (o:ℝ)) - 2^60 * (4 * 2^100 - 2 * (o:ℝ))) /
            (2^60 * (5 * 2^100 - 4 * (o:ℝ))) := by
        rw [div_sub_div _ _ (by positivity) hpos'.ne']
      rw [e0, e1, abs_div, abs_of_pos (mul_pos (by positivity) hpos'),
        div_le_div_iff₀ (mul_pos (by positivity) hpos') (by positivity)]
      linarith
    have hre := (Complex.abs_re_le_norm _).trans (orbit_error i.val)
    have hcos : (Complex.exp
        (Complex.I * ((Real.pi * (2 * (i.val:ℝ) + 1) / 800 : ℝ) : ℂ))).re = Real.cos θ := by
      rw [mul_comm, hθ]
      exact Complex.exp_ofReal_mul_I_re _
    rw [Complex.sub_re, hcos] at hre
    change |_ - ((orbit i.val).1 : ℝ)/2^100| ≤ _ at hre
    rw [← ho, ← he] at hre
    have hi : ((i.val : ℝ) + 1) / 10^20 ≤ 400 / 10^20 := by
      have : ((i.val + 1 : Nat) : ℝ) ≤ ((400 : Nat) : ℝ) := by exact_mod_cast i.isLt
      push_cast at this
      gcongr
    have h2 := closed_close _ e (400/10^20) (Real.abs_cos_le_one _) (hre.trans hi) (by norm_num)
    rw [abs_sub_comm] at h2
    refine (abs_sub_le _ ((4 - 2*e)/(5 - 4*e)) _).trans ((add_le_add h1 h2).trans ?_)
    norm_num
  · exact absurd hc (by simp)

/-- `Σ m⁴ / 2^m = 150`, as a bound on partial sums. -/
theorem sum_four (N : Nat) : ∑ m ∈ Finset.range N, (1/2 : ℝ)^m * (m:ℝ)^4 =
    150 - (1/2)^N * (2*(N:ℝ)^4 + 8*(N:ℝ)^3 + 36*(N:ℝ)^2 + 104*N + 150) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- `Σ m⁶ / 2^m = 9366`, as a bound on partial sums. -/
theorem sum_six (N : Nat) : ∑ m ∈ Finset.range N, (1/2 : ℝ)^m * (m:ℝ)^6 =
    9366 - (1/2)^N * (2*(N:ℝ)^6 + 12*(N:ℝ)^5 + 90*(N:ℝ)^4 + 520*(N:ℝ)^3 + 2250*(N:ℝ)^2 +
      6492*N + 9366) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Method error of wave `m` for the 400-cell run. -/
theorem factor400 (m : Nat) :
    |schemeFactor 0.01 (_root_.dx * _root_.dx) (fun _ => _root_.dt) 400 223 m -
      heatFactor (1/100) 6 1 m| ≤ 14095/10^12 * (m:ℝ)^4 + 7/10^13 * (m:ℝ)^6 := by
  have h := factor_error (n := 400) (fun _ => _root_.dt) 223 params400 (fun _ _ => step400)
    (by norm_num) (1/100) 6 1 stepTime (by norm_num) (by norm_num) (by norm_num [stepTime])
    (fun _ _ => FluxWitnessP2.dt_ok.2.le) m
  refine h.trans ?_
  obtain ⟨D, hD⟩ : ∃ D, D = effD 0.01 (_root_.dx * _root_.dx) (6/(400 : Nat)) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by
    rw [hD, effD_exact]
    norm_num [heat_rounding.storedD, heat_rounding.storedQ]
  have T0 : 0 ≤ storedTime (fun _ => _root_.dt) 223 := by
    rw [storedTime400]
    norm_num [stepTime]
  have cap0 : 0 ≤ stepTime := by norm_num [stepTime]
  have k0 : 0 ≤ waveK 6 m := by
    unfold waveK
    positivity
  have k1 : (waveK 6 m)^2 ≤ (m:ℝ)^2 := by
    have h7 : waveK 6 m = m * (Real.pi / 6) := by unfold waveK; ring
    have h6 : Real.pi / 6 ≤ 1 := by linarith [Real.pi_le_four]
    rw [h7, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity) h6)
  have active : activeTime (D * (waveK 6 m)^2) stepTime (storedTime (fun _ => _root_.dt) 223) ≤
      storedTime (fun _ => _root_.dt) 223 := by
    unfold activeTime
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have rate : D * (6/(400 : Nat))^2 * (waveK 6 m)^4/12 + D^3 * (waveK 6 m)^6 * stepTime^2/6 ≤
      methodRate D (6/(400 : Nat)) (waveK 6 m) stepTime := by
    unfold methodRate
    have : 0 ≤ D^2 * (6/((400 : Nat):ℝ))^2 * (waveK 6 m)^6/12 * stepTime := by positivity
    linarith
  have m1 := method400_wave m
  have dr := drift400
  rw [← hD] at m1 dr ⊢
  have s1 : (D * (6/(400 : Nat))^2 * (waveK 6 m)^4/12 + D^3 * (waveK 6 m)^6 * stepTime^2/6) *
      activeTime (D * (waveK 6 m)^2) stepTime (storedTime (fun _ => _root_.dt) 223) ≤
      14094/10^12 * (m:ℝ)^4 + 7/10^13 * (m:ℝ)^6 := by
    have r0 : 0 ≤ D * (6/((400 : Nat):ℝ))^2 * (waveK 6 m)^4/12 +
        D^3 * (waveK 6 m)^6 * stepTime^2/6 := by positivity
    exact (mul_le_mul_of_nonneg_left active r0).trans
      ((mul_le_mul_of_nonneg_right rate T0).trans m1)
  have s2 : (waveK 6 m)^2 * |D * storedTime (fun _ => _root_.dt) 223 - 1/100 * 1| ≤
      (m:ℝ)^4 * (1/10^18) := by
    refine mul_le_mul (k1.trans ?_) dr (abs_nonneg _) (by positivity)
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · have : (1:ℝ) ≤ m := by exact_mod_cast h0
      exact pow_le_pow_right₀ this (by norm_num)
  have s3 : 14094/10^12 * (m:ℝ)^4 + (m:ℝ)^4 * (1/10^18) ≤ 14095/10^12 * (m:ℝ)^4 := by
    have : 0 ≤ (m:ℝ)^4 := by positivity
    nlinarith
  linarith

/-- **The run with infinitely many waves, with no hypotheses.** Running `solve` on the stored values
gives 400 finite numbers within `2.13 × 10⁻⁶` of the exact solution at time 1. -/
theorem series_run_error :
    (_root_.solve seriesStart).size = 400 ∧ AllFinite 400 (_root_.solve seriesStart) ∧
      ∀ i : Fin 400, |val (_root_.solve seriesStart) i -
        cosineSeries (fun m => (1/2)^m) (1/100) 6 (cell (6/(400 : Nat)) i) 1| ≤ 213 / 10^8 := by
  have hA (i : Fin 400) : |val seriesStart i| ≤ 3 := by
    have h1 := seriesStart_close i
    have h2 : |cosineSeries (fun m => (1/2)^m) (1/100) 6 (cell (6/(400 : Nat)) i) 0| ≤ 2 := by
      have h3 : HasSum (fun m : ℕ => (1/2 : ℝ)^m) 2 := hasSum_geometric_two
      rw [← Real.norm_eq_abs]
      unfold cosineSeries
      refine tsum_of_norm_bounded h3 fun m => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^m)]
      exact mul_le_of_le_one_right (by positivity) (profile_le_one _ _ _ _ (by norm_num))
    have h4 := abs_sub_abs_le_abs_sub (val seriesStart i)
      (cosineSeries (fun m => (1/2)^m) (1/100) 6 (cell (6/(400 : Nat)) i) 0)
    have h5 : (1:ℝ)/10^15 ≤ 1 := by norm_num
    linarith
  obtain ⟨hsz, hfin, herr⟩ := series_error (n := 400) (fun _ => _root_.dt) 223 (by norm_num)
    params400 (fun _ _ => step400) seriesStart seriesStart_size seriesStart_finite (by norm_num)
    (1/100) 6 1 (by norm_num) (by norm_num) (fun m => (1/2)^m) half_summable (1/10^15) 3
    seriesStart_close hA (by norm_num) (by norm_num)
  have total : ∑' m : ℕ, |(1/2 : ℝ)^m| *
      |schemeFactor 0.01 (_root_.dx * _root_.dx) (fun _ => _root_.dt) 400 223 m -
        heatFactor (1/100) 6 1 m| ≤ 14095/10^12 * 150 + 7/10^13 * 9366 := by
    refine Real.tsum_le_of_sum_range_le (fun m => by positivity) fun N => ?_
    have h1 : ∑ m ∈ Finset.range N, |(1/2 : ℝ)^m| *
        |schemeFactor 0.01 (_root_.dx * _root_.dx) (fun _ => _root_.dt) 400 223 m -
          heatFactor (1/100) 6 1 m| ≤
        ∑ m ∈ Finset.range N, (14095/10^12 * ((1/2 : ℝ)^m * (m:ℝ)^4) +
          7/10^13 * ((1/2 : ℝ)^m * (m:ℝ)^6)) := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^m)]
      refine (mul_le_mul_of_nonneg_left (factor400 m) (by positivity)).trans (le_of_eq (by ring))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_four, sum_six] at h1
    have p1 : 0 ≤ (1/2:ℝ)^N * (2*(N:ℝ)^4 + 8*(N:ℝ)^3 + 36*(N:ℝ)^2 + 104*N + 150) := by
      positivity
    have p2 : 0 ≤ (1/2:ℝ)^N * (2*(N:ℝ)^6 + 12*(N:ℝ)^5 + 90*(N:ℝ)^4 + 520*(N:ℝ)^3 +
      2250*(N:ℝ)^2 + 6492*N + 9366) := by positivity
    linarith
  rw [solve_eq_run, FluxWitnessP2.steps_eq]
  refine ⟨hsz, hfin, fun i => (herr i).trans ?_⟩
  have h6 := add_le_add_left (add_le_add_left total ((1:ℝ)/10^15)) (13 * ((223 : Nat):ℝ) * 3 / 2^53)
  norm_num at h6 ⊢
  linarith

end FluxWitnessP4
