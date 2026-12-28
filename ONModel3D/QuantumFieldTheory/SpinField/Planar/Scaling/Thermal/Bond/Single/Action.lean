module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation
import Mathlib.Tactic.FieldSimp

/-! Scale the actual annular observations by pulling back both
magnetic components. The volume exponent is retained in the action
on fields. A scaling law makes this action isometric in L². -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped InnerProductSpace Topology

def reciprocalScale (a : Spacing) : Spacing := ⟨a.val⁻¹,inv_pos.mpr a.property⟩

def field (Δ : ℝ) (a : Spacing) : Field 2 →L[ℝ] Field 2 :=
  a.val ^ (Δ - 3) • ((Dilation.pull (reciprocalScale a)).precomp ℝ)

def resize (Δ : ℝ) (a : Spacing) (F : Test) : Test :=
  F.compContinuous ⟨_,(field Δ a).continuous⟩

theorem field_mul (Δ : ℝ) (a b : Spacing) (ω : Field 2) :
    field Δ (Dilation.mesh a b) ω = field Δ a (field Δ b ω) := by
  apply ContinuousLinearMap.ext
  intro g
  change (a.val*b.val) ^ (Δ-3) * ω (Dilation.pull (reciprocalScale (Dilation.mesh a b)) g) =
    a.val ^ (Δ-3) * (b.val ^ (Δ-3) * ω (Dilation.pull (reciprocalScale b)
      (Dilation.pull (reciprocalScale a) g)))
  rw [Real.mul_rpow a.property.le b.property.le,mul_assoc]
  refine congrArg (fun p => a.val ^ (Δ-3) * (b.val ^ (Δ-3) * ω p)) ?_
  apply SchwartzMap.ext
  intro x
  change g ((a.val*b.val)⁻¹ • x) = g (a.val⁻¹ • b.val⁻¹ • x)
  rw [mul_inv,smul_smul]

theorem resize_mul (Δ : ℝ) (a b : Spacing) (F : Test) :
    resize Δ (Dilation.mesh a b) F = resize Δ b (resize Δ a F) := by
  ext ω
  exact congrArg F (field_mul Δ a b ω)

theorem resize_one (Δ : ℝ) (F : Test) : resize Δ ⟨1,one_pos⟩ F = F := by
  ext ω
  apply congrArg F
  apply ContinuousLinearMap.ext
  intro g
  change (1:ℝ) ^ (Δ-3) * ω (Dilation.pull (reciprocalScale ⟨1,one_pos⟩) g) = ω g
  rw [Real.one_rpow,one_mul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  change g ((1:ℝ)⁻¹ • x) = _
  rw [inv_one,one_smul]

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem preserves (hs : Scales Q Δ) (a : Spacing) :
    MeasurePreserving (field Δ a) Q.toMeasure Q.toMeasure := by
  let r := reciprocalScale a
  let c := a.val ^ (Δ-3)
  let g := fun ω : Field 2 => ω.comp (Dilation.pull r)
  have hg : Continuous g := ((Dilation.pull r).precomp ℝ).continuous
  have he : Q.map g = Q.map (fun ω => r.val ^ (Δ-3) • ω) := hs r
  have hm := congrArg ProbabilityMeasure.toMeasure he
  simp only [ProbabilityMeasure.toMeasure_map] at hm
  refine ⟨(field Δ a).continuous.measurable,?_⟩
  change Q.toMeasure.map ((fun ω : Field 2 => c • ω) ∘ g) = _
  rw [← Measure.map_map (continuous_const_smul _).measurable hg.measurable,hm,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  have hi : c * r.val ^ (Δ-3) = 1 := by
    rw [show r.val = a.val⁻¹ from rfl,Real.inv_rpow a.property.le]
    exact mul_inv_cancel₀ (Real.rpow_pos_of_pos a.property _).ne'
  simp only [Function.comp_def,smul_smul,hi,one_smul,Measure.map_id']

def action (hs : Scales Q Δ) (a : Spacing) : Magnetic Q →ₗᵢ[ℝ] Magnetic Q :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (preserves hs a)

theorem action_probe (hs : Scales Q Δ) (a : Spacing) (F : Test) :
    action hs a (probe Q F) = probe Q (resize Δ a F) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (probe Q F) (preserves hs a)).trans ?_
  exact ((preserves hs a).quasiMeasurePreserving.ae_eq_comp
    (BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F)).trans
    (BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ (resize Δ a F)).symm

theorem resize_inner (hs : Scales Q Δ) (a : Spacing) (F G : Test) :
    ⟪probe Q (resize Δ a F),probe Q (resize Δ a G)⟫_ℝ = ⟪probe Q F,probe Q G⟫_ℝ := by
  rw [← action_probe hs,← action_probe hs,LinearIsometry.inner_map_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
