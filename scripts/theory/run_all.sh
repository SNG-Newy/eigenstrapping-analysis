#!/bin/bash
# Run every simulation, then draw the figures and print the tables. See README.rst for running times.
set -euo pipefail
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python}
export THEORY_RESULTS=${THEORY_RESULTS:-$PWD/results}

$PYTHON make_modes.py

# Fig. 1 and Table 3
$PYTHON fig1_closed_form.py
$PYTHON fig1_heterogeneity.py
$PYTHON make_lattice_maps.py
$PYTHON fig1_lattice.py
$PYTHON fig1_adapted_modes.py
$PYTHON fig1_dimensions.py

# Section 2.4
$PYTHON norm_bound.py

# Fig. 2 and Tables 4 to 6
$PYTHON fig2_truncation.py
$PYTHON fig2_variogram.py
$PYTHON fig2_metric.py
$PYTHON fig2_exponent.py
$PYTHON fig2_exponent_estimated.py
$PYTHON fig2_association.py

# Fig. 3 and Tables 7 and 8
$PYTHON fig3_homogeneity.py
$PYTHON fig3_larger_p.py
$PYTHON fig3_subjects.py
$PYTHON fig3_slope.py

# Fig. 4: the last version of the toolbox that rotated the modes, and the installed version
OLD=$THEORY_RESULTS/eigenstrapping_b916302
if [ ! -d "$OLD" ]; then
    git clone --quiet https://github.com/SNG-Newy/eigenstrapping "$OLD"
    git -C "$OLD" checkout --quiet b916302
fi
PYTHONPATH="$OLD${PYTHONPATH:+:$PYTHONPATH}" $PYTHON fig4_timing.py old
$PYTHON fig4_timing.py new

# Fig. 5
$PYTHON fig5_bartlett.py

for i in 1 2 3 4 5; do $PYTHON plot_fig$i.py; done
$PYTHON print_tables.py
