module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Counter


/-! The retained outer functional transfers from finite patterns
to their norm limit. Summability at the limit is supplied separately,
so no bound uniform in depth on infinite tails is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid

open MeasureTheory Filter Set Critical
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Topology Classical

variable {m n B : ℕ} {R v : ℝ} {D : Finset Site} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

open Radial

theorem shell_limit (hB : Odd B) (hb : 1 < B) (hv : v ≤ 1/2) (h : D ⊆ box m)
    (f : Point 2 → ℝ) (hf : ∀ i, IntegrableOn f (strip v D i)) {s : ℝ}
    (hs : HasSum (fun i => ∫ y in strip v D i, f y) s) :
    ordinary (fun j => ∫ y in band B (edge m) j, f y)
      (s - ∑ i ∈ box m, ∫ y in strip v D i, f y) := by
  unfold ordinary
  simp only [band_sum hB hb hv h f hf]
  exact (hs.comp (levels m hB hb)).sub_const _

theorem recovered {H : Submodule ℝ (E →L[ℝ] ℝ)} {x : ℕ → E} {y : E}
    (hr : represents H x y)
    (hB : Odd B) (hb : 1 < B) (hv : v ≤ 1/2) (h : D ⊆ box m)
    (f : Point 2 → ℝ) (hf : ∀ i, IntegrableOn f (strip v D i)) {s : ℝ}
    (hs : HasSum (fun i => ∫ z in strip v D i, f z) s)
    {L : E →L[ℝ] ℝ} (hL : L ∈ H)
    (he : ∀ n, L (x n) = ∑ j ∈ Finset.range n, ∫ z in band B (edge m) j, f z) :
    s = (∑ i ∈ box m, ∫ z in strip v D i, f z) + L y := by
  have ht := shell_limit hB hb hv h f hf hs
  have hy := hr L hL _ ((show Tendsto _ atTop _ from ht).congr (fun n => (he n).symm))
  exact (eq_sub_iff_add_eq'.mp hy).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid
end
