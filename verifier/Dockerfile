FROM ubuntu:24.04@sha256:fe81560990fae86dc4743202b2cb4d3df98d0bcf949173cecef15ce1127ef852
# Build only through setup_tools.sh: it checks every input and disables networking.
ARG INPUTS_SHA256
LABEL org.consensus-fast.build-inputs=$INPUTS_SHA256
COPY packages/ /packages/
COPY SHA256SUMS /packages/SHA256SUMS
COPY IMAGE_PACKAGES.tsv /expected-packages.tsv
RUN cd /packages && sha256sum --check --strict SHA256SUMS \
    && DEBIAN_FRONTEND=noninteractive apt-get -o Dir::Etc::sourcelist=- -o Dir::Etc::sourceparts=- install -y --no-install-recommends /packages/*.deb \
    && LC_ALL=C dpkg-query -W '-f=${Package}\t${Version}\t${Architecture}\n' > /unsorted-packages.tsv \
    && LC_ALL=C sort /unsorted-packages.tsv > /actual-packages.tsv \
    && diff -u /expected-packages.tsv /actual-packages.tsv \
    && rm -rf /packages /var/lib/apt/lists/* /var/cache/apt/archives/* /actual-packages.tsv /unsorted-packages.tsv
ENV PATH=/opt/lean/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
ENV HOME=/tmp LEAN_PREFIX=/opt/lean PYTHONDONTWRITEBYTECODE=1
WORKDIR /project
