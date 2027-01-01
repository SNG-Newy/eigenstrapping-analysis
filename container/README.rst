Replicating analyses with Docker
================================

This directory contains files to generate a Docker container that can be used to re-run the analyses in the paper without the need to install extra software or re-invent the wheel (beyond Docker, of course). You can download the image on `OSF <https://osf.io/download/hv7q5>`_

* ``gen_docker.sh``: this script generates the Docker image
* ``eigenstrapping_analysis.Dockerfile``: the Docker build target generated from ``gen_docker.sh`` used to build the Docker image

Once you've `downloaded <https://osf.io/download/hv7q5>`_ the image and put it in this directory, or built the Docker image by running ``sh gen_docker.sh``, in order to reproduce the analyses, run the following:

.. code-block:: bash

    docker import container/eigenstrapping_analysis.tar.gz eigenstrapping_analysis:latest &&\
        docker run -w ${PWD}                                                               \
        -v ${PWD}/container/license.txt:/opt/freesurfer-6.0.0-min/license.txt:ro           \
        -it eigenstrapping_analysis                                                        \
        /neurodocker/startup.sh                                                            \
        make all

If you get errors like `permission denied while trying to connect to the Docker daemon socket` and so on, try running the above with `sudo` prepended to the `docker` commands. Also, this will take a very long time unless you're running it on a HPC! Try to run the `make` with other options (see `here <../README.rst>`_)

NOTE: You need your own FreeSurfer license file, because the image does not include one. It is free from the `FreeSurfer website <https://surfer.nmr.mgh.harvard.edu/registration.html>`_. Save it in this folder as ``license.txt``, and the command above makes it available in the container. Git ignores this file, so that your license is not committed by accident.
