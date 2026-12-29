module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Gibbs

/-! The same one-site comparison holds up to the free boundary, with no dependence on the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight

open Filter MeasureTheory Set Real
open scoped Topology
open StatisticalMechanics PhaseDiagram
open Stiffness.Decouple
open scoped InnerProductSpace
open Angle (turn step step_pos)

variable {Λ : Finset Site} {x : Site}

def shift (Λ : Finset Site) (x : Site) (t : ℝ) : Pattern 2 Λ ≃ₜ Pattern 2 Λ :=
  Homeomorph.piCongrRight fun i => if i.val = x then turn t else Homeomorph.refl _

theorem shift_apply (η : Pattern 2 Λ) (x : Site) (t : ℝ) (i : ↥Λ) :
    shift Λ x t η i = if i.val = x then turn t (η i) else η i := by
  change (if i.val = x then turn t else Homeomorph.refl _) (η i) = _
  split <;> rfl

theorem shift_preserving (Λ : Finset Site) (x : Site) (t : ℝ) :
    MeasurePreserving (shift Λ x t) (reference 2 Λ) (reference 2 Λ) := by
  refine measurePreserving_pi (fun _ : ↥Λ => sphereLaw 2) (fun _ => sphereLaw 2)
    (f := fun i => ⇑(if i.val = x then turn t else Homeomorph.refl _)) ?_
  intro i
  split
  · exact Angle.preserved _
  exact MeasurePreserving.id _

theorem shift_fill (hx : x ∈ Λ) (σ : SpinConfiguration 2) (η : Pattern 2 Λ) (t : ℝ) :
    fillRegion Λ σ (shift Λ x t η) = move x t (fillRegion Λ σ η) := by
  funext y
  by_cases hy : y = x
  · subst y
    simp only [move,Function.update_self,fillRegion,dite_eq_left hx,shift_apply,ite_true]
  rw [move,Function.update_of_ne hy]
  by_cases hm : y ∈ Λ
  · simp only [fillRegion,dite_eq_left hm,shift_apply,ite_eq_right hy]
  simp only [fillRegion,dite_eq_right hm]

theorem change_shift (η : Pattern 2 Λ) (x : Site) (t : ℝ) :
    Change x t (field Λ 0 η) (field Λ 0 (shift Λ x t η)) := by
  have hn (ζ : Pattern 2 Λ) (y : Site) : ‖field Λ 0 ζ y‖ ≤ 1 := by
    rw [field]
    split
    · exact spin_bound _
    simp
  refine ⟨hn _,hn _,?_,?_⟩
  · intro y hy
    simp only [field,shift_apply,ite_eq_right hy]
  intro y
  by_cases hy : y ∈ Λ
  · simp only [field,dite_eq_left hy,shift_apply]
    split
    · rw [norm_sub_rev]
      exact Angle.norm_sub _ _
    rw [sub_self,norm_zero]
    positivity
  simp only [field,dite_eq_right hy,sub_self,norm_zero]
  positivity

theorem cube (β : ℝ) (hx : x ∈ Λ) : Comparison (XY.freeLaw β Λ) x β := by
  let Z := ∫ η, weight β Λ 0 η ∂reference 2 Λ
  have hZ : 0 < Z := partition_pos β Λ 0
  have hw := (integrable_weight (N := 2) β Λ 0).div_const Z
  have hn (η : Pattern 2 Λ) : 0 ≤ weight β Λ 0 η / Z := div_nonneg (exp_pos _).le hZ.le
  have hf := (continuous_fill (N := 2) Λ XY.aligned).measurable
  refine comparison hw hn hf (event hw hn hf ?_) ?_
  · rw [XY.freeLaw,volumeLaw,ProbabilityMeasure.toMeasure_map]
    rfl
  intro t
  refine ⟨shift Λ x t,shift_preserving Λ x t,(shift Λ x t).measurableEmbedding,
    fun η => shift_fill hx _ η t,?_⟩
  intro η
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((change_shift η x t).compare β (incidentBonds Λ)) hZ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight
end
