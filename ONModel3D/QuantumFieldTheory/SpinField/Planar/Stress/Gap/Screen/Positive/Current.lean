module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.BondCurrent
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Current

/-! The graph variation is the oriented lattice current tested against a discrete gradient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open XY.Current (internalBonds internalLift mem_internal)
open scoped InnerProductSpace

variable {Ω D : Finset Site}

private theorem generator_apply (z : SpinSpace 2) :
    (Capacity.generator (N := 2) 0 1).op z = Current.generator z := by
  rw [Capacity.generator, Infrared.planeGenerator_apply, Length.inner_pole, Length.inner_pole]
  rfl

def gradient (D : Finset Site) (φ : Site → ℝ) : Observable := fun σ =>
  ∑ e ∈ internalBonds D, (φ (target e) - φ e.1) * Current.bond betaChi e.2 e.1 σ

private theorem edge_current (o : ↥Ω) (h : D ⊆ Ω) (φ : Site → ℝ)
    (σ : Pattern 2 Ω) (e : ↥(internalBonds D)) :
    let f := internalLift h e
    (φ (target e.val) - φ e.val.1) *
      Current.bond betaChi e.val.2 e.val.1 (fillRegion Ω (exterior 0) σ) =
    XY.freeCoupling betaChi D Ω f * (values Ω φ (first o f) - values Ω φ (last o f)) *
      ⟪(σ (first o f)).val, (Capacity.generator (N := 2) 0 1).op (σ (last o f)).val⟫_ℝ := by
  intro f
  obtain ⟨ha,hb⟩ := mem_internal.mp e.property
  have he : XY.freeCoupling betaChi D Ω f = betaChi := ite_eq_left (mem_internal.mp e.property)
  have hx : first o f = ⟨e.val.1,h ha⟩ := dite_eq_left (h ha)
  have hy : last o f = ⟨target e.val,h hb⟩ := dite_eq_left (h hb)

  rw [he, hx, hy, Current.bond, Stiffness.current]
  change (φ (target e.val) - φ e.val.1) *
      (betaChi * ⟪Current.generator ((fillRegion Ω (exterior 0) σ e.val.1).val),
        (fillRegion Ω (exterior 0) σ (target e.val)).val⟫_ℝ) = _
  simp only [fillRegion, dite_eq_left (h ha), dite_eq_left (h hb), values,
    ← generator_apply, (Capacity.generator (N := 2) 0 1).skew]
  ring

theorem current_eq (o : ↥Ω) (h : D ⊆ Ω) (φ : Site → ℝ) (σ : Pattern 2 Ω) :
    sample Ω (gradient D φ) (XY.points _ σ) =
      Capacity.current (first o) (last o) (XY.freeCoupling betaChi D Ω)
        0 1 (values Ω φ) σ := by
  rw [sample, Homeomorph.symm_apply_apply, gradient, Capacity.current]
  rw [← Finset.sum_coe_sort]
  refine Fintype.sum_of_injective (internalLift h) (internalLift h).injective _ _ ?_
    (edge_current o h φ σ)
  intro e he
  have hn : ¬ (e.val.1 ∈ D ∧ target e.val ∈ D) := fun hm =>
    he ⟨⟨e.val, mem_internal.mpr hm⟩, rfl⟩
  rw [XY.freeCoupling, ite_eq_right hn, zero_mul, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive
end
