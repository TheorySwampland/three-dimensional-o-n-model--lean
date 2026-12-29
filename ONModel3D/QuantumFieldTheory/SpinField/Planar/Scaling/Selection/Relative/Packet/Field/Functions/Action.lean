module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Functions.Reading

/-! Rotations of the two test coordinates and composition of the induced field maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Filter Critical Recovery.Smooth.Exterior QFTInfra.Foundation
open Recovery.Layer.Match Recovery.Letter.Restart.Symmetry
open Meet.Restart.Tagged.Omit
open scoped Topology Classical
open Stress

private theorem spin_product (s t : Recovery.Letter.Restart.Symmetry.Spin)
    (f : SpinTest 2) (x : Point 2) :
    spin (s*t) (f x) = spin s (spin t (f x)) := by
  have hs (j : Fin (2:ℕ+)) : (s*t).sign j = t.sign j * s.sign (t.perm j) := by
    change (if t.flip j ^^ s.flip (t.perm j) then (-1:ℝ) else 1) = _
    cases ht : t.flip j <;> cases hv : s.flip (t.perm j) <;> simp [Signed.sign,ht,hv]
  conv_lhs => rw [← sum_component_project f, sum_apply, map_sum]
  conv_rhs => rw [← sum_component_project f, sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let y := projectTest (N := 2) j f
  change spin (s*t) (componentTest (N := 2) j y x) =
    spin s (spin t (componentTest (N := 2) j y x))
  rw [spin_component (s*t) j y x,spin_component t j y x,map_smul,
    spin_component s (t.perm j) y x,hs,mul_smul]
  rfl

theorem transform_product (g h : Group3) (ω : Field 2) :
    transform h (transform g ω) = transform (g*h) ω := by
  apply ContinuousLinearMap.ext
  intro f
  change ω (spatial g.1 (internal g.2 (spatial h.1 (internal h.2 f)))) =
    ω (spatial (g.1*h.1) (internal (g.2*h.2) f))
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  change spin g.2 (spin h.2 (f ((point h.1).symm ((point g.1).symm x)))) =
    spin (g.2*h.2) (f ((point (g.1*h.1)).symm x))
  rw [map_mul,spin_product]
  rfl

theorem transform_ae {μ : FieldLaw 2} {Δ : ℝ} (hc : ConformalLaw μ Δ)
    (ho : Critical.Interaction.OrthogonalLaw μ) (g : Group3) :
    MeasurePreserving (transform g) μ.toMeasure μ.toMeasure := by
  have hp : μ.map (fun ω => (1:ℝ) • ω) = μ := by
    apply Subtype.ext
    change μ.toMeasure.map (fun ω => (1:ℝ) • ω) = μ.toMeasure
    simp
  simpa only [hp] using transform_preserving hc ho g 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
