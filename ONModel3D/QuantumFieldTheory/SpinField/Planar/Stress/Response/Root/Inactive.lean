module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Crop

/-! A short chain rooted outside the active cells is zero, even in
the posterior of the full marked table. This exact vanishing is
independent of all observed values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Root (Nets)
open Scaling


variable {N : Nets} {b : Bool} {w : Nets.Sample} {n : ℕ} {h A L : ℝ}
    {u : Test} {R : Local.Region u}

def atRoot {I : Type} (T : Grid.Table (I ⊕ Fin 2)) (j : I) :
    Grid.Table (I ⊕ Fin 2) :=
  {T with root := .inl j}

theorem Ready.width (s : Ready R n A h) : h * Mesh.depth A h ≤ 1 := by
  linarith [s.small]

theorem Ready.buffer (s : Ready R n A h) : h * Mesh.depth A h ≤ R.margin.radius := by
  have hp := s.spacing
  have hm := s.depth
  have hs : 0 ≤ h * Mesh.depth A h := by positivity
  linarith [s.away, (mesh n).property.le]

theorem Ready.inactive (s : Ready R n A h)
    (N : Nets) (b : Bool) (w : Nets.Sample) (ν : Grid.Law)
    (z : Spacing → Spacing) (W : Grid.Window) (c : ℝ) (x y : Point 2)
    (j : Grid.Net.Index N.k L) (hj : N.anchor w (b,j.val) ∉ R.roots (mesh n))
    (p : Probe.Sample (Grid.Net.Index N.k L ⊕ Fin 2)) :
    let T := markedTable N b w W ν z n h L c x y
    report ν (atRoot T j) u (h * Mesh.depth A h) p = 0 := by
  intro T
  let U := atRoot T j
  let a := N.anchor w (b,j.val)
  let o := position (mesh n) a
  obtain ⟨v, hv⟩ := R.flat o (mt (R.mem_roots _ _).mpr hj)
  have he : ‖U.pos U.root - o‖ ≤ (mesh n).val :=
    anchor_error ((N.wide_frame w.1 b).mem_labels.mpr
      (show N.anchor w (b,j.val) = a from rfl)) n
  have hf : Flux.Flat (Flux.field (velocity u.stream)) (U.pos U.root) (h * Mesh.depth A h) v := by
    intro q hq
    apply hv
    have hp := s.spacing
    have hm := s.depth
    have hs : 0 ≤ h * Mesh.depth A h := by positivity
    exact (norm_sub_le_norm_sub_add_norm_sub q _ _).trans
      ((add_le_add hq he).trans (by linarith [s.flat]))
  let Y := Posterior.output U.signal p
  exact (congrArg₂ (· + ·) (Probe.rooted_flat ν Y s.width hf 2)
    (Probe.rooted_flat ν Y s.width hf 3)).trans (add_zero _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
