module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Row

/-! The column attached to one original support contributes only
if the parent neighborhood meets that support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space


open Reference Finset
open Projection (Canvas)
open scoped Classical

variable {X Y J : Type} [Fintype X] [Fintype Y]
    {c : Canvas X} {d : Canvas Y}
    {G : Finset X → Type} [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {H : Finset Y → Type} [∀ s, NormedAddCommGroup (H s)] [∀ s, NormedSpace ℂ (H s)]

variable {f : Finset X → Finset J} {p : J → Finset Y} {v : ∀ j, H (p j)}
    {N : Y → Finset X} {D R : ℝ}

def column (d : Canvas Y) (f : Finset X → Finset J) (p : J → Finset Y)
    (v : ∀ j, H (p j)) (s : Finset X) := ∑ j ∈ f s, d.inject ℂ H (p j) (v j)

omit [Fintype X] [Fintype Y] in
theorem column_off {s : Finset X} {y : Y}
    (hh : ∀ j ∈ f s, ∀ t ∈ p j, ∃ x ∈ N t, x ∈ s)
    (hy : ¬ ∃ x ∈ N y, x ∈ s) : ‖(column d f p v s).val y‖ = 0 := by
  apply le_antisymm _ (norm_nonneg _)
  refine (row_sum d (f s) p v y).trans_eq (sum_eq_zero fun j hj => ?_)
  exact row_off (d := d) (fun he => hy (hh j hj y he)) _

omit [Fintype X] in
theorem column_on {s : Finset X}
    (hs : ∀ j ∈ f s, p j ∈ d.live) (v : ∀ j, H (p j)) (y : Y) :
    ‖(column d f p v s).val y‖ ≤ ∑ j ∈ f s, ‖v j‖ :=
  (row_sum d (f s) p v y).trans (sum_le_sum fun j hj => row_on (hs j hj) _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
