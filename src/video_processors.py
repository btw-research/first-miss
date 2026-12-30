# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy==2.4.4", "torch==2.11.0", "torchvision==0.26.0", "transformers==5.5.0"]
# ///
"""Audit source IDs through synthetic colors in Qwen3-VL output patches.

The sparse sensor uses one normalized red sample. A separate pass reads
green and blue to recover the full ID and compares it with metadata.
"""

from numbers import Integral

import torch
from transformers.models.qwen3_vl.video_processing_qwen3_vl import Qwen3VLVideoProcessor


def _metadata_ids(values):
    """Normalize an integer array without truncating fractional frame positions."""
    if hasattr(values, "tolist"):
        values = values.tolist()
    if not isinstance(values, (list, tuple)) or any(
        isinstance(i, bool) or not isinstance(i, Integral) for i in values
    ):
        raise TypeError("expected a sequence of integer metadata IDs")
    return [int(i) for i in values]


def patches(processor, n, m, *, report=()):
    """Return a parity sensor and a full audit for the same synthetic video."""
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    if not 2 <= m <= n <= 65536 or any(not 0 <= i < m for i in report):
        raise ValueError("invalid frame counts or reporting position")
    p = processor.patch_size
    assert processor.temporal_patch_size == 2 and 1 < n <= 65536
    t = torch.arange(n)
    channels = torch.stack(((t % 2)*255, t % 256, t//256), dim=1).to(torch.uint8)
    video = channels[:, :, None, None].expand(n, 3, p*2, p*2)
    out = processor.preprocess(videos=video, do_sample_frames=True, num_frames=m,
                               do_resize=False, return_metadata=True, return_tensors="pt")
    patch = out.pixel_values_videos
    assert out.video_grid_thw.tolist() == [[(m+1)//2, 2, 2]]
    assert patch.shape == (4*((m+1)//2), 3*2*p*p)

    def read(i):
        return int(patch[(i//2)*4, (i % 2)*p*p] > 0)

    def audit():
        # Take one spatial sample from each member of each temporal pair.
        px = patch[::4].reshape(-1, 3, 2, p*p)[:, :, :, 0].permute(0, 2, 1).reshape(-1, 3)
        rgb = (px*torch.tensor(processor.image_std)+torch.tensor(processor.image_mean))*255
        assert (rgb-rgb.round()).abs().max() < 0.0001
        colors = rgb.round().long().tolist()
        assert all(0 <= value <= 255 for color in colors for value in color)
        ids = [green + 256*blue for _, green, blue in colors]
        assert all(0 <= source < n for source in ids)
        assert all(red == 255*(source % 2) for (red, _, _), source in zip(colors, ids))
        assert all(read(i) == ids[i] % 2 for i in range(m))

        metadata = _metadata_ids(out.video_metadata[0].frames_indices)
        assert len(metadata) == m
        for i in report:
            print(f"Slot {i} decoded RGB {tuple(colors[i])} -> ID {ids[i]}, metadata {metadata[i]}.")
        assert ids == metadata + metadata[-1:] * (m % 2)
        if m % 2:
            print(f"Padding slot {m} repeats ID {ids[-1]}.")
        return ids[:m]

    return read, audit
