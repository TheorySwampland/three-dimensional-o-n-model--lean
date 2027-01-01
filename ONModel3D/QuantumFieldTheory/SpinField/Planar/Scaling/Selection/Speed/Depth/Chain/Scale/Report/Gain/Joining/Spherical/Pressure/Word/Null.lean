module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Table

/-! Normalization and sign symmetry hold term by term, including the empty family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Reference Reference.Tuning Finset Translation.Vacuum
open Projection (Canvas)
open scoped Classical Topology

variable {X V : Type} [Fintype X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {σ : V →L[ℝ] V}

namespace Table

variable (t : Table c ι σ)

omit [Fintype X] in
theorem zero : t.total 0 = 1 := by
  unfold total
  rw [sum_eq_single ∅]
  · refine Eq.trans (congrArg (t.joint ∅) ?_) t.empty
    funext i
    exact map_zero _
  · intro s _ hs
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hs
    exact (t.joint s).map_coord_zero ⟨i,hi⟩ (map_zero _)
  · intro h
    exact (h ((blocks t.H).mem_families.mpr ⟨empty_subset _,fun i hi =>
      (notMem_empty i hi).elim⟩)).elim

omit [Fintype X] in
theorem extension (x : V) : t.total (ι x) = (t.layer.Z x : ℂ) := by
  rw [t.measured]
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im,total,Complex.im_sum]
  exact sum_eq_zero fun s hs => t.real s hs x

omit [Fintype X] in
theorem symmetry (x : V) : t.layer.Z (σ x) = t.layer.Z x := by
  rw [t.measured,t.measured]
  exact congrArg Complex.re (sum_congr rfl fun s hs => t.even s hs x)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
