"""
Download the data for the cortical analyses
"""
from pathlib import Path

from eigenstrapping import datasets as toolbox
from neuromaps.datasets import fetch_annotation

# maps that come from neuromaps, and how to ask for them
NEUROMAPS = {
    'HCP_structural': [dict(source='hcps1200', desc='myelinmap'),
                       dict(source='hcps1200', desc='thickness')],
    'abagen_PC1': [dict(source='abagen', desc='genepc1')],
    'margulies2016_gradient01': [dict(source='margulies2016', desc='fcgradient01')],
    'neurosynth': [dict(source='neurosynth', desc='cogpc1')],
}

def fetch_data(name, data_dir='.', **properties):
    """
    Download a dataset, from neuromaps if it is one of `NEUROMAPS` and from
    the toolbox if not.

    Parameters
    ----------
    name : str
        Name of the dataset, e.g. 'neurosynth' or 'eigenmodes'
    data_dir : str, optional
        Folder for the data. Maps from neuromaps go in the subfolder `name`.
        Default is the current folder
    properties : str, optional
        Properties of the files to get from the toolbox, e.g. ``hemi='lh'``.
        Default is every file of the dataset

    Returns
    -------
    list or dict or str
        Names of the files. For neuromaps, a list with one item for each map.

    """
    if name not in NEUROMAPS:
        return toolbox.fetch_data(name=name, data_dir=str(data_dir), **(properties or {'space': 'all'}))
    
    folder = Path(data_dir, name)
    folder.mkdir(parents=True, exist_ok=True)
    
    return [fetch_annotation(data_dir=str(folder), **query) for query in NEUROMAPS[name]]
