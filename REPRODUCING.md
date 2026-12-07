<!-- Package reader generated from REPRODUCING.md
Source SHA-256: e102696d3a7c71789d76d6198671215489212f9bcdf96f79f4d15c3cb62cf5e3
Generation: common/stage.py
-->

# Reproduce Paper III

From the unpacked edition, use Python 3.13 for the ordinary arithmetic replays. Use Pandoc 3.9.0.2, Tectonic 0.16.9 and the prepared v33 cache for the reader files.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B render.py --out-dir .
~~~

## Ordinary arithmetic

~~~sh
frontier=support/counting/archive/erdos-code/var/validation/p0365-subquarter-deep-review-20261125/screened/review
python3.13 -B "$frontier/frontier_global_profile.py"
python3.13 -B support/efra/check_budget.py
python3.13 -B support/efra/check_lattice_controls.py
~~~

Expect the two independent-basis maxima $8576/43065$ and $792193/3973536$, a largest upward-rounded residual bound $0.19919736$, 2,570 lattice comparisons including 57 equalities, and 32 real-weight controls. The EFRA scripts come from `3d0ba64c8d1fa13593169dde02651f369d8e81d2`. The prepared source derives the analytic implication of each finite budget.

## Lean replay source

The unpacked `lean/` selection and `evidence/source-manifest.json` bind all 259 input files of the inspected replay. Verify the exact tar with the following command.

~~~sh
gzip -dc evidence/checked-source.tar.gz | shasum -a 256
~~~

Expect `831ac1735ecce30864fd84c5e3499f213cc63ac8bb2ca2924a93dc985c512422`. With the selected Lean/Lake 4.35.0 toolchain and pinned dependencies available, the public-source build entry is:

~~~sh
cd lean
lake build +E365Global.Unconditional
~~~

The six-checker and protected runs are evidenced by the retained checks. This native build command rechecks the selected theorem's source proof. See the [formal scope](FORMAL_VERIFICATION.md) for the independent check modes and separate statement witnesses.
