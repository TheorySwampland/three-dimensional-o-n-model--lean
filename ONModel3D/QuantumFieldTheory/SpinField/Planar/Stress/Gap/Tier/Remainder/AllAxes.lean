module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Diagonal

/-! # Rotation polynomials on every unit axis of a finite level -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {B : Form E} {V : Submodule ℝ E}
    {x : E} {m : ℕ} {z : Space}

/-- Intertwining a generator also intertwines its annihilating polynomial. -/
theorem related_zero {X Y : Module.End ℝ E} (h : Carries V X Y)
    (hv : ∀ v ∈ V, X v ∈ V) (hy : ∀ v ∈ V, relation m Y v = 0)
    (hm : m ≤ 4) (hx : x ∈ V) : relation m X x = 0 := by
  obtain ⟨D,hd⟩ := h
  have h₁ := (hd x hx).2
  have h₂ := (hd _ (hv _ hx)).2
  have h₃ := (hd _ (hv _ (hv _ hx))).2
  have h₄ := (hd _ (hv _ (hv _ (hv _ hx)))).2
  have h₅ := (hd _ (hv _ (hv _ (hv _ (hv _ hx))))).2
  apply D.injective
  rw [map_zero, ← hy _ (hd _ hx).1]
  interval_cases m <;> simp only [relation,map_add,map_smul,h₅,h₄,h₃,h₂,h₁]

section Level

variable [FiniteDimensional ℝ V] (h : A.Law) (hb : A.Radial B)
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V) (hs : ∀ y ∈ V, A.Spin m y)
    (hm : m ≤ 4)
include h hb hv hs hm

theorem along_relation (hz : ‖z‖ = 1) (x : E) (hx : x ∈ V) :
    relation m (along A z) x = 0 :=
  related_zero (carry_axis h hb.toPositive hv hz) (along_mem hv z)
    (fun _ hy => axis_relation h hb hv hy (hs _ hy) hm 2) hm hx

theorem along_square (hz : ‖z‖ = 1) (hx : x ∈ V) :
    rotor m (along A z) (rotor m (along A z) x) = ((-1:ℝ)^m) • x := by
  obtain ⟨D,hD⟩ := carry_rotor h hb.toPositive hv hz hm
  apply D.injective
  rw [(hD _ (rotor_mem (along_mem hv z) hx m)).2.2,(hD x hx).2.2,
    axis_square h hb hv (hD x hx).1 (hs _ (hD x hx).1) hm, map_smul]

end Level

theorem face_carry (h : A.Law) (hb : Grading.Positive B) [FiniteDimensional ℝ V]
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V) :
    ∃ D : E ≃ₗ[ℝ] E, ∀ x ∈ V, D x ∈ V ∧
      D (rotor 4 (along A face) x) = rotor 4 (A.T 2) (D x) ∧
      D ((A.T 0 + A.T 1) x) = Real.sqrt 2 • A.T 2 (D x) := by
  obtain ⟨D,hD⟩ := carry_rotor h hb hv face_unit (by decide : 4 ≤ 4)
  refine ⟨D,fun x hx => ⟨(hD _ hx).1,(hD _ hx).2.2,?_⟩⟩
  rw [← (hD _ hx).2.1,along_face,LinearMap.smul_apply,map_smul,smul_smul,
    mul_inv_cancel₀ (by positivity),one_smul]

theorem face_vector (A : Action E) (x : E) :
    rotor 2 (along A face) x = x + (A.T 0 + A.T 1) ((A.T 0 + A.T 1) x) := by
  rw [rotor_two,along_face,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
    smul_smul,smul_smul,mul_assoc,← sq,inv_pow,Real.sq_sqrt (by norm_num),
    mul_inv_cancel₀ (by norm_num),one_smul]

theorem face_spinor (A : Action E) (x : E) :
    Real.sqrt 2 • rotor 1 (along A face) x =
      rotor 1 (A.T 0) x + rotor 1 (A.T 1) x := by
  rw [rotor_one,rotor_one,rotor_one,along_face,LinearMap.smul_apply,smul_comm (Real.sqrt 2),
    smul_smul (Real.sqrt 2),mul_inv_cancel₀ (by positivity),one_smul,LinearMap.add_apply,
    smul_add]

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
