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

# Fig. 2
$PYTHON fig2_bartlett.py

# Section 2.4
$PYTHON norm_bound.py

# Fig. 3 and Tables 4 to 6
$PYTHON fig3_truncation.py
$PYTHON fig3_variogram.py
$PYTHON fig3_metric.py
$PYTHON fig3_exponent.py
$PYTHON fig3_exponent_estimated.py
$PYTHON fig3_association.py

# Fig. 4 and Tables 7 and 8
$PYTHON fig4_homogeneity.py
$PYTHON fig4_larger_p.py
$PYTHON fig4_subjects.py
$PYTHON fig4_slope.py

# Fig. 5: the last version of the toolbox that rotated the modes, and the installed version
OLD=$THEORY_RESULTS/eigenstrapping_b916302
if [ ! -d "$OLD" ]; then
    git clone --quiet https://github.com/SNG-Newy/eigenstrapping "$OLD"
    git -C "$OLD" checkout --quiet b916302
fi
PYTHONPATH="$OLD${PYTHONPATH:+:$PYTHONPATH}" $PYTHON fig5_timing.py old
$PYTHON fig5_timing.py new

# Fig. 6: choosing the rule of the automatic test on the right hemisphere, and checking it on the left
$PYTHON fig6_rule.py
$PYTHON fig6_automatic.py

# Appendix A
$PYTHON fitted_models.py
$PYTHON figA_examples.py
$PYTHON figA_error.py
$PYTHON figA_parameters.py
$PYTHON figA_calibration.py
$PYTHON figA_valid.py
$PYTHON figA_vertices.py

for i in 1 2 3 4 5 6 A; do $PYTHON plot_fig$i.py; done
$PYTHON print_tables.py
