module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Resolution

/-! Charge idempotence follows from strict pairing on the positive
cone and positivity of the complement. This applies to every vector
before choosing a signed preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model

open Selection.Threshold (Fiber)
open Mixing (Order)
open Delete.Exterior (Motion)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {P : Fiber} {χ ψ : P.Charge} {x : P.E}

theorem projects (h : Order P χ) (hx : x ∈ P.positive) :
    P.project χ (P.project χ x) = P.project χ x := by
  have he : P.project χ (x - P.project χ x) = 0 := by
    by_contra hn
    have hp := P.strict χ _ (h.complement x hx) hn
    rw [P.pairing,inner_sub_left,P.pairing,sub_self] at hp
    exact (lt_irrefl _ hp)
  rw [map_sub] at he
  exact (sub_eq_zero.mp he).symm

theorem determines (h : Order P χ) (he : ∀ z ∈ P.positive, ⟪z,x⟫_ℝ = 0) : x = 0 := by
  have hx := (h.dual x).mpr fun z hz => by rw [real_inner_comm,he z hz]
  exact inner_self_eq_zero.mp (he _ hx)

variable [CompleteSpace P.E]

theorem project (h : Order P χ) (x : P.E) :
    P.project χ (P.project χ x) = P.project χ x := by
  refine ext_inner_right ℝ fun y => ?_
  let w := adjoint (P.project χ) y
  have he : adjoint (P.project χ) w - w = 0 := by
    apply determines h
    intro z hz
    rw [inner_sub_right,ContinuousLinearMap.adjoint_inner_right]
    unfold w
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
      projects h hz,sub_self]
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right,
    show adjoint (P.project χ) (adjoint (P.project χ) y) = _ from sub_eq_zero.mp he,
    ContinuousLinearMap.adjoint_inner_right]

theorem exchange {G : Motion P} (h : Order P χ) (hc : G.Charge χ ψ) (x : P.E) :
    P.project ψ (G.J (P.project χ x)) = G.J (P.project χ x) := by
  rw [← hc.flip,project h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model
end
