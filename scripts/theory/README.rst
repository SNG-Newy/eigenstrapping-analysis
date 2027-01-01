Simulations for the theory paper
================================

These scripts run every simulation in our follow-up paper on the theory of eigenstrapping, draw its five figures and print its tables. They are independent of the other folders in this repository.

Requirements
------------

* `eigenstrapping <https://github.com/SNG-Newy/eigenstrapping>`_, installed from GitHub (this brings in ``neuromaps``, ``nibabel``, ``numpy``, ``scipy``, ``scikit-learn``, ``joblib`` and ``matplotlib``)
* `Connectome Workbench <https://www.humanconnectome.org/software/get-connectome-workbench>`_, only to check our FWHM estimate in ``fig2_truncation.py``, which skips the check if ``wb_command`` is not found
* ``netneurotools`` and ``parspin``, only for ``fig4_timing.py old``. Version 0.2.4 of ``netneurotools`` does not import with SciPy 1.17, because it uses a function that SciPy 1.14.1 has and 1.17 does not.

The fsaverage5 surface and the gene expression map are downloaded by ``neuromaps`` the first time they are needed. The cognitive map comes with the toolbox.

Running
-------

.. code-block:: bash

    make theory

or run ``scripts/theory/run_all.sh``. To run one script, go to ``scripts/theory``, run ``make_modes.py`` once, and then the script. ``fig1_lattice.py``, ``fig2_variogram.py``, ``fig2_exponent.py``, ``fig2_exponent_estimated.py`` and ``fig3_larger_p.py`` also need ``make_lattice_maps.py``.

Results go to ``scripts/theory/results``, or to the folder in the environment variable ``THEORY_RESULTS``. A full run needs about 9 GB of disk space, most of it for the anisotropic operators, which are saved the first time they are used. It takes a few hours on 12 cores. The slowest scripts are ``fig3_larger_p.py`` (50 minutes), ``fig3_homogeneity.py`` (30 minutes) and ``make_lattice_maps.py`` with ``fig1_lattice.py`` (20 minutes).

All seeds are fixed. Running times in Fig. 4 depend on the computer.

What each script makes
----------------------

====================================  =======================================
Script                                Output
====================================  =======================================
``fig1_closed_form.py``               Fig. 1A, Table 3
``fig1_heterogeneity.py``             Fig. 1B, Table 3
``make_lattice_maps.py``              heterogeneous maps for Figs. 1, 2 and 3
``fig1_lattice.py``                   Fig. 1C and 1D, Table 3
``fig1_adapted_modes.py``             Fig. 1E, Table 3
``fig1_dimensions.py``                Fig. 1F, Table 3
``norm_bound.py``                     bound at s = 1, Section 2.4
``fig2_truncation.py``                Fig. 2A, Table 4
``fig2_variogram.py``                 Fig. 2B
``fig2_metric.py``                    Fig. 2C, Table 3
``fig2_exponent.py``                  Fig. 2D, Table 6
``fig2_exponent_estimated.py``        Fig. 2D, Table 6
``fig2_association.py``               Fig. 2E and 2F, Tables 3 and 5
``fig3_homogeneity.py``               Fig. 3A and 3B, Table 7
``fig3_larger_p.py``                  Fig. 3C and 3D
``fig3_subjects.py``                  Fig. 3E, Table 8
``fig3_slope.py``                     Fig. 3F
``fig4_timing.py``                    Fig. 4
``fig5_bartlett.py``                  Fig. 5
====================================  =======================================

``plot_fig1.py`` to ``plot_fig5.py`` draw the figures, and ``print_tables.py`` prints Tables 3 to 8.

Shared code is in ``surface.py`` (modes, smoothness and truncation), ``nulls.py`` (coefficient rotation and p-values), ``operators.py`` (anisotropic and variable exponent operators and their estimators) and ``lattice.py`` (heterogeneous maps).

Fig. 4 compares two versions of the toolbox. The older one is commit ``b916302``, the last to rotate the modes themselves. ``fig4_timing.py`` passes the seed to its rotations so that both versions draw the same ones.
