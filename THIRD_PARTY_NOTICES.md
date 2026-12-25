# Third-party notices

The Apache License 2.0 in `LICENSE` covers the work of codebydaksh. It does not cover the files below.

## Why3 and Frama-C model files

These two files were exported by Frama-C/WP as part of the recorded evidence. They are also inside the RC2 archives in
`release-assets/`. They come from Frama-C and [Why3](https://www.why3.org/) and stay under the GNU Lesser General Public License, version 2.1.

- `rc2/evidence/c2-wp-postcondition-export-20261107/run-mUCtyS/model-cfloat.mlw`
- `rc2/evidence/c2-wp-postcondition-export-20261107/run-mUCtyS/model-ieee_float.mlw`

## Mathlib and FloatLib

The Lean proofs build on two libraries, which are downloaded at build time and are not part of this
repository: [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache License 2.0) and
[FloatLib](https://github.com/lean-dojo/FloatLib) (MIT License).

Some proofs in `phase2/FloatBridge.lean` and `phase3/WideBridge.lean` follow proofs in FloatLib closely.
The clearest case is `zero_mantissa_finite`, which follows
`toReal_ofModel_roundWithAccuracy_zero_eq_roundAt`. FloatLib's licence:

```
MIT License

Copyright (c) 2026 FloatLib

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
