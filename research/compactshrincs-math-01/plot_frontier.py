"""Render the exact finite parameter frontier (optional matplotlib dependency)."""

import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


HERE = Path(__file__).resolve().parent
rows = list(csv.DictReader((HERE / "frontier.csv").open()))
colors = ["#9b3e20", "#b37b16", "#006e90", "#34745c", "#75518c"]
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                     "svg.hashsalt": "compactshrincs-math-01"})
fig, ax = plt.subplots(figsize=(10.4, 6.2), constrained_layout=True)
for chains, color in zip(range(18, 23), colors):
    selected = [r for r in rows if int(r["chains"]) == chains]
    x = [int(r["keygen_chain_links_per_leaf"]) for r in selected]
    y = [int(r["verify_chain_links"]) for r in selected]
    size = int(selected[0]["wire_16_slots_bytes"])
    ax.plot(x, y, color=color, linewidth=2, label=f"{chains} chains · {size} B")
    ax.scatter(x[0], y[0], color=color, s=36, zorder=3)
ax.scatter([480], [240], color="#333333", marker="D", s=50, zorder=4)
ax.annotate("Official 32-chain baseline\n596 B; 240 verification links",
            (480, 240), xytext=(1100, 125),
            arrowprops={"arrowstyle": "-", "color": "#555555"}, fontsize=9)
ax.annotate("20-chain candidate\n404 B; radix 92",
            (1820, 835), xytext=(3100, 1030), color="#006e90",
            arrowprops={"arrowstyle": "-", "color": "#006e90"}, fontsize=10)
ax.set(xlabel="Chain links to generate one leaf's endpoints",
       ylabel="Chain links to verify one signature", xlim=(0, 5800), ylim=(0, 1450))
ax.set_title("CompactSHRINCS: exact work frontier", loc="left", fontsize=17, pad=32)
ax.text(0, 1.025, "16-slot signatures · mean digest trials ≤ 65.675841 · uniform radices 2–256",
        transform=ax.transAxes, fontsize=10, color="#444444")
ax.grid(alpha=0.2)
ax.spines[["top", "right"]].set_visible(False)
ax.legend(title="Signature size with full authentication path", loc="upper right", frameon=False)
fig.text(0.995, -0.025,
         "Exact integer counts. Chain links exclude PRFs, digest search, tree hashing and codec work.",
         ha="right", fontsize=8, color="#555555")
fig.savefig(HERE / "frontier.svg", metadata={"Date": None}, bbox_inches="tight")
svg = HERE / "frontier.svg"
svg.write_text("\n".join(line.rstrip() for line in svg.read_text().splitlines()) + "\n")
fig.savefig(HERE / "frontier.png", dpi=170, metadata={"Software": "compactshrincs-math-01"}, bbox_inches="tight")
print("Rendered frontier.svg and frontier.png from frontier.csv")
