Code for "Generation of surrogate brain maps preserving spatial autocorrelation through random rotation of geometric eigenmodes"
--------------------------------------------------------------------------------------------------------------------------------

.. image:: ./_static/main_figure.jpg
  :scale: 20%
  :align: center

This repository
===============

contains code and tools for the analyses in the manuscript

* Koussis, N. C., Pang, J. C., Jeganathan, J., Paton, B., Fornito, A., Robinson, P. A., Misic, B., & Breakspear, M. (2024). Generation of surrogate brain maps preserving spatial autocorrelation through random rotation of geometric eigenmodes. bioRxiv, 2024-02. `<https://doi.org/10.1101/2024.02.07.579070>`_

If you want to replicate some of the core analyses in your own environment, check out the `<scripts>`_ folder, particularly the ones contained in the `<scripts/cortical>`_, `<scripts/subcortical>`_, and `<scripts/simulation>`_ folders. Otherwise, refer to the `easy setup <README.rst#Easy-setup-and-running>`_ section below. Some of the scripts are `missing <README.rst#missing-scripts>`_.

Dependencies
============

In order to reproduce the simulated and subcortical analyses, you will need the following

* `gmsh <https://gmsh.info>`_
* `Connectome Workbench <https://www.humanconnectome.org/software/get-connectome-workbench>`_
* `Freesurfer (version 6.0.3 or higher) <https://surfer.nmr.mgh.harvard.edu/>`_, with your own `license file <https://surfer.nmr.mgh.harvard.edu/registration.html>`_
* `Eigenstrapping, of course <https://github.com/SNG-Newy/eigenstrapping>`_
* `parspin <https://github.com/netneurolab/markello_spatialnulls>`_

Easy setup and running
======================

Just want to start the analyses already?

.. code-block:: bash
    
    git clone https://github.com/nikitas-k/eigenstrapping_analysis
    cd eigenstrapping_analysis
    conda env create -f environment.yml
    conda activate eigenstrapping_analysis
    make all

Make sure you've installed (and correctly sourced) the dependencies above. 

If you find yourself in the position to use a Docker image, try running our image that contains the packages that we used to run our analyses, and run it all there. The image should take care of all the dependencies for you, and run it in the same operating environment that we performed our analyses in. You can find more info `here <./container/README.rst>`_.

NOTE: Running ``make all`` will take a couple of days on a HPC, probably a week or two on a laptop (could be more; untested). All you should have to do is sit back and it'll take care of everything - famous last words. Be aware that there is quite a large file requirement as well (>100GB); be sure you have the space to run this.

Re-running specific analyses
============================

If you just want to re-run specific analyses, you can pass different arguments to the ``make`` command. Each analysis can be re-run with ``make <target>`` where ``<target>`` is one or more of the following

* ``cortical``: Run all cortical analyses, necessary for generating Figs. 1, 2, and 4.
* ``subcortical``: Run all subcortical analyses, necessary for generating Fig. 5.
* ``simulations``: Run all simulated analyses, necessary for generating Figs. 3 and 6.
* ``plot_cortical``: Generate Figs. 1, 2, and 4.
* ``plot_subcortical``: Generate Fig. 5.
* ``plot_simulations``: Generate Figs. 3 and 6.
* ``supp_cortical``: Run all supplementary cortical analyses and generate supplementary figures.
* ``supp_simulations``: Run all supplementary simulated analyses and generate supplementary figures.
* ``theory``: Run the simulations for our follow-up paper on the theory of eigenstrapping, and generate its figures and tables. This is not part of ``make all``. See `scripts/theory <scripts/theory/README.rst>`_.

The results in the theory paper are also proved in Lean 4. The proofs are in `lean-pkg <lean-pkg/README.md>`_. They are not needed to run the analyses.

Each of these including ``make all`` can be sped up dramatically by having access to multiple cpu threads (although it's important to note that the computational time analysis in ``supp_cortical`` is ALWAYS run with one thread even if there is more than one available).

Missing scripts
===============

These scripts from the original paper are empty in this repository, and do nothing when they are run:

* ``scripts/subcortical/generate_subcortical_surrogates.py``
* ``scripts/subcortical/run_subcortical_nulls.py``
* ``scripts/simulations/run_simulated_nulls_parallel.py``
* ``scripts/simulations/generate_texture.py``
* ``scripts/simulations/combine_outputs.py``
* ``scripts/plot_cortical/viz_hcp_nulls.py``
* ``scripts/plot_cortical/viz_use_case_nulls.py``
* ``scripts/plot_subcortical/viz_subcortical_nulls.py``
* ``scripts/supp_cortical/compare_brainsmash_eigenstrapping.py``
* ``scripts/supp_cortical/compute_residuals_amplitude_adjustment.py``
* ``scripts/supp_simulations/plot_moran.py``

``scripts/subcortical/fetch_data.py`` has a description but no code. This means that ``make all`` does not reproduce every analysis and figure in the original paper. The scripts for the theory paper (``make theory``) are complete.

License information
===================

This repository is licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (``CC BY-NC 4.0``). The full text is in the `LICENSE <LICENSE>`_ file. Some scripts are based on another project and stay under its license, which is in `NOTICE.md <NOTICE.md>`_.
