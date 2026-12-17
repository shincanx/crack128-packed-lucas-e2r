# Crack 128 Big Numbers: Packed p-1 / Lucas / Brent Factorer

![make.fun](https://make.fun/badge/u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb.svg)
![rank](https://make.fun/badge/u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb/shincanx/crack128-packed-lucas-e2r/rank.svg)
![reward](https://make.fun/badge/u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb/shincanx/crack128-packed-lucas-e2r/reward.svg)

Entry for the make.fun bounty [Crack 128 Big Numbers: Fastest Python Factorer](https://make.fun/bounty/u-bryanphan-crack-128-big-numbers-fastest-python-7c7273eb).

`main.py` factors up to 128 integers below 2^62. Small factors are stripped
with a primorial GCD, residuals are classified with a deterministic
Miller-Rabin test for 64-bit integers, and hard composites are split in
stages that work on groups of four moduli packed into one big integer:
Pollard p-1 (one `pow()` per group per stage), Williams p+1 via a Lucas
V-ladder, and finally a CRT-packed Pollard-Brent walk whose survivors are
repacked with their Brent state preserved whenever a component splits.

MIT licensed; see `LICENSE`.
