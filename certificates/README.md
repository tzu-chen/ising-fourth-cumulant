# Exact finite certificates

Run `python3 -B verify.py` in this directory with Python 3.10 or newer and
assertions enabled. The reference outputs were produced with CPython 3.15.2.
The seven suites run serially, without a network connection or external
packages. Each suite returns a small dictionary. The runner checks the status
and compares the serialized bytes with the matching file in [results](results/).
To keep a fresh copy, use `python3 -B verify.py --save ../replay` with a new
directory. The reference files are read-only inputs to the comparison.

## Guide to the checks

| Section | Inputs and program | Reference output | What to look for |
| --- | --- | --- | --- |
| §3.1 | [colours.py](checks/colours.py) | [colours.json](results/colours.json) | The 256 sign inputs divide into nine supports. Also checks 923 connected labelled simple graphs and spin sums on two graphs. |
| §§3–4 | [examples.py](checks/examples.py) | [examples.json](results/examples.json) | Direct sums for 74,613 monomials, four allocations, weights from −2 to 2 and nine endpoint tests. |
| §3.1 | [multigraphs.py](checks/multigraphs.py) | [multigraphs.json](results/multigraphs.json) | Compare the counts from two lists of edge allocations on 520 multigraphs and an extra ladder. Check connectivity on 400 of them and the ladder. |
| §3.2 | [transport.py](checks/transport.py) | [transport.json](results/transport.json) | Three labelled totals and 5,763 spin inequalities, including repeated marks. |
| §4 | [spin_sums.py](checks/spin_sums.py) | [spin_sums.json](results/spin_sums.json) | Four two-site probes on a nine-site path and an integrated test on an eight-site cycle. The path rules out the trial coefficient 1/4 in the finite bound. |
| §8 | [response.py](checks/response.py) | [response.json](results/response.json) | Bond derivatives by spin sums and by component deletion, including 1,450 fourth-cumulant responses. |
| §§7–10 | [residual.py](checks/residual.py) | [residual.json](results/residual.json) | Exact and noisy prediction, 1,759 repeated-label identities, component laws, jumps, clocks, resolvents and 112 exchanges of arms. |

Each program's `run()` specifies its examples. [common.py](checks/common.py)
contains the shared boundary, spin and matrix operations. The multigraph
seed 20261128 selects examples. All sums and comparisons use integers or
rational numbers. There are no Monte Carlo estimates.

The residual suite deliberately reverses a sign, omits an indicator and
drops one orientation of a bond in three separate controls. Positive
rejection counts for these variants are expected. The exchange calculation
tests the algebra with independently chosen weights and penalties. The
analytic argument also needs estimates with the linked parameters in §9.
