Simulations for the theory paper
================================

These scripts run every simulation in our follow-up paper on the theory of eigenstrapping, draw its figures and print its tables. They are independent of the other folders in this repository.

Requirements
------------

* `eigenstrapping <https://github.com/SNG-Newy/eigenstrapping>`_, installed from GitHub (this brings in ``neuromaps``, ``nibabel``, ``numpy``, ``scipy``, ``scikit-learn``, ``joblib`` and ``matplotlib``). Fig. 6 needs a version with ``compare_maps_auto``.
* `Connectome Workbench <https://www.humanconnectome.org/software/get-connectome-workbench>`_, only to check our FWHM estimate in ``fig3_truncation.py``, which skips the check if ``wb_command`` is not found
* ``netneurotools`` and ``parspin``, only for ``fig5_timing.py old``. Version 0.2.4 of ``netneurotools`` does not import with SciPy 1.17, because it uses a function that SciPy 1.14.1 has and 1.17 does not.

The fsaverage5 surface and the gene expression map are downloaded by ``neuromaps`` the first time they are needed. The cognitive map comes with the toolbox.

Running
-------

.. code-block:: bash

    make theory

or run ``scripts/theory/run_all.sh``. To run one script, go to ``scripts/theory``, run ``make_modes.py`` once, and then the script. ``fig1_lattice.py``, ``fig3_variogram.py``, ``fig3_exponent.py``, ``fig3_exponent_estimated.py``, ``fig4_larger_p.py`` and ``fig6_automatic.py`` also need ``make_lattice_maps.py``.

Results go to ``scripts/theory/results``, or to the folder in the environment variable ``THEORY_RESULTS``. A full run needs about 9 GB of disk space, most of it for the anisotropic operators, which are saved the first time they are used. It takes a few hours on 12 cores. The slowest scripts are ``fig4_larger_p.py`` and ``fig6_automatic.py`` (50 minutes each), ``fig4_homogeneity.py`` and ``figA_error.py`` (30 minutes each), ``figA_calibration.py`` and ``figA_valid.py`` (20 minutes each) and ``make_lattice_maps.py`` with ``fig1_lattice.py`` (20 minutes).

All seeds are fixed. The signs of the modes of the anisotropic operators are arbitrary, so results that use them differ slightly each time these modes are computed. Running times in Fig. 5 depend on the computer.

What each script makes
----------------------

====================================  =======================================
Script                                Output
====================================  =======================================
``fig1_closed_form.py``               Fig. 1A, Table 3
``fig1_heterogeneity.py``             Fig. 1B, Table 3
``make_lattice_maps.py``              heterogeneous maps for Figs. 1, 3, 4 and 6
``fig1_lattice.py``                   Fig. 1C and 1D, Table 3
``fig1_adapted_modes.py``             Fig. 1E, Table 3
``fig1_dimensions.py``                Fig. 1F, Table 3
``fig2_bartlett.py``                  Fig. 2
``norm_bound.py``                     bound at s = 1, Section 2.4
``fig3_truncation.py``                Fig. 3A, Table 4
``fig3_variogram.py``                 Fig. 3B
``fig3_metric.py``                    Fig. 3C, Table 3
``fig3_exponent.py``                  Fig. 3D, Table 6
``fig3_exponent_estimated.py``        Fig. 3D, Table 6
``fig3_association.py``               Fig. 3E and 3F, Tables 3 and 5
``fig4_homogeneity.py``               Fig. 4A and 4B, Table 7
``fig4_larger_p.py``                  Fig. 4C and 4D
``fig4_subjects.py``                  Fig. 4E, Table 8
``fig4_slope.py``                     Fig. 4F
``fig5_timing.py``                    Fig. 5
``fig6_rule.py``                      rule of the automatic test, Section 3.12
``fig6_automatic.py``                 Fig. 6
``fitted_models.py``                  check of the fits, Section A.6
``figA_examples.py``                  Figs. A1A and A2A
``figA_error.py``                     Figs. A1B and A2B
``figA_parameters.py``                Figs. A1C and A2C
``figA_calibration.py``               Figs. A1D and A2D
``figA_valid.py``                     Figs. A1E and A2E
``figA_vertices.py``                  test with 2,500 modes, Section A.7
====================================  =======================================

``plot_fig1.py`` to ``plot_fig6.py`` and ``plot_figA.py`` draw the figures, and ``print_tables.py`` prints Tables 3 to 8.

Shared code is in ``surface.py`` (modes, smoothness and truncation), ``nulls.py`` (coefficient rotation and p-values), ``operators.py`` (anisotropic and variable exponent operators and their estimators), ``lattice.py`` (heterogeneous maps), ``map_pairs.py`` (pairs of maps for Fig. 6) and ``fitted_models.py`` (models fitted to the map, for Appendix A).

Fig. 5 compares two versions of the toolbox. The older one is commit ``b916302``, the last to rotate the modes themselves. ``fig5_timing.py`` passes the seed to its rotations so that both versions draw the same ones.
