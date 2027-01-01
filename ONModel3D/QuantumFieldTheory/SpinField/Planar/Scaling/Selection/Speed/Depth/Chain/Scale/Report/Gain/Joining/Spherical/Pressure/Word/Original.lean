module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Board

/-! Disjoint readings of the original variables recover the actual partition with no dependence on mixed inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Reference Reference.Tuning Finset Translation.Vacuum
open Projection (Canvas)
open scoped Classical Topology

variable {X V : Type} [Fintype X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {σ : V →L[ℝ] V}

variable {J : Type} {P : J → Type} [∀ j, NormedAddCommGroup (P j)]

namespace Board

variable (b : Board c ι σ P)

omit [Fintype X] [∀ j, NormedAddCommGroup (P j)] in
theorem original (s : Finset (Finset X)) (x : V) :
    b.layer.read (∏ i ∈ s, b.layer.graph x i) = b.joint (s.val.map (b.atom x)) :=
  read_prod b.joint s (b.atom x)

omit [Fintype X] [∀ j, NormedAddCommGroup (P j)] in
theorem partition (x : V) :
    b.layer.Z x = (∑ s ∈ (blocks b.H).families c.live, b.joint (s.val.map (b.atom x))).re := by
  unfold Layer.Z Gas.partition
  rw [map_sum]
  exact congrArg Complex.re (sum_congr rfl fun s _ => b.original s x)

end Board

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
