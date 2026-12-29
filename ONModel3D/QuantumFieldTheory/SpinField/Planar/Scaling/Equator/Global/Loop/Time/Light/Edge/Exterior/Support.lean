module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Total

/-! # Local support outside a fixed region of a lattice row -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter
open Equator.Plane (Bit block)
open Equator.Plane.Bridge (Row)

def rowOutside (W : Ultrafilter (ℕ × ℕ)) (Y : Ultra.operators Wave.Layer) (i : ℕ)
    (B : Finset UniqueCFT.Entropy.Sweep.Site) : Prop :=
  ∀ᶠ q : ℕ × ℕ in W, ∃ s : Finset Bit, Disjoint s (block q.2 B) ∧
    ∃ hs : s ⊆ Patch.total (i, q), ∃ M : Matrix (Row s) (Row s) ℂ,
      Y.val (i, q) = Wave.onRegion hs M

variable {W : Ultrafilter (ℕ × ℕ)} {X Y : Ultra.operators Wave.Layer} {i : ℕ}
  {B : Finset UniqueCFT.Entropy.Sweep.Site}

theorem rowOutside_dagger (hY : rowOutside W Y i B) :
    rowOutside W (Recover.dagger Y) i B := by
  filter_upwards [hY] with q hq
  obtain ⟨s, hd, hs, M, hM⟩ := hq
  refine ⟨s, hd, hs, star M, ?_⟩
  change star (Y.val (i, q)) = _
  rw [hM, Recover.star_onRegion]

theorem rowOutside_commute (hX : Plane.rowOn W X i B) (hY : rowOutside W Y i B) :
    ∀ᶠ q : ℕ × ℕ in W, Commute (X.val (i, q)) (Y.val (i, q)) := by
  filter_upwards [hX, hY] with q hx hy
  obtain ⟨hs, M, hM⟩ := hx
  obtain ⟨s, hd, ht, N, hN⟩ := hy
  rw [hM, hN]
  exact Wave.disjoint_commute hd.symm hs ht M N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
