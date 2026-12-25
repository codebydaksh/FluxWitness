# Third-party notices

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
