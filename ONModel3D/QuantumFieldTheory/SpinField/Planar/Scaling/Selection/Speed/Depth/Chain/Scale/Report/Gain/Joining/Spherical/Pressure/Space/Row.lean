module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Root

/-! A parent row sees only labels registered on its support.
The bound counts each contributor once on this row. -/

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

omit [Fintype Y] in
theorem row_off {t : Finset Y} {y : Y} (hy : y ∉ t) (v : H t) :
    ‖(d.inject ℂ H t v).val y‖ = 0 := by
  rw [d.row]
  refine sum_eq_zero fun i hi => ?_
  have he : i ≠ t := fun h => hy (h ▸ (mem_filter.mp hi).2)
  rw [d.at_other ℂ H he,norm_zero]

theorem row_on {t : Finset Y} (ht : t ∈ d.live) (v : H t) (y : Y) :
    ‖(d.inject ℂ H t v).val y‖ ≤ ‖v‖ :=
  (norm_le_pi_norm (d.inject ℂ H t v).val y).trans_eq (d.inject_norm ℂ H t ht v)

variable {S : Finset J} {p : J → Finset Y} {v : ∀ j, H (p j)}

omit [Fintype Y] in
theorem row_sum (d : Canvas Y) (S : Finset J) (p : J → Finset Y)
    (v : ∀ j, H (p j)) (y : Y) :
    ‖(∑ j ∈ S, d.inject ℂ H (p j) (v j)).val y‖ ≤
      ∑ j ∈ S, ‖(d.inject ℂ H (p j) (v j)).val y‖ := by
  rw [Submodule.coe_sum,Finset.sum_apply]
  exact norm_sum_le _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
