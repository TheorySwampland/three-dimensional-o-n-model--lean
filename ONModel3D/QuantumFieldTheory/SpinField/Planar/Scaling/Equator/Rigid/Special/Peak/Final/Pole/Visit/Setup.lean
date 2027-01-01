module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Visit.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Position
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fit the deposition width, sensor and outer cutoff into the same comparison scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp}

open Peak (Sample)

variable {r : Rates} {k N : ℕ} {γ C K L R x y t : ℝ} {j : ℕ}


theorem Budget.setup (h : Budget r k γ) (hL : 0 ≤ L) (hx : 2 ≤ x)
    (hm : x ≤ 2*(γ*s.depth L R j)) (ht : t ∈ Icc (0:ℝ) 1) :
    Spot.Setup (s.frame r L R j) (s.window r L R j) t (exp (rate k*x)) (exp (-(rate k*x))) ∧
    exp (-(r.b_h*s.depth L R j)) ≤ exp (-(rate k*x))/2 := by
  let M := s.depth L R j
  have hx₀ := (by norm_num : (0:ℝ) ≤ 2).trans hx
  have hp := h.payment hx₀ hm
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_right
    (by linarith only [hm,hx₀] : 0 ≤ γ*s.depth L R j) h.positive
  have h₁ : 2*(rate k*x) ≤ r.b_f*M := hp.trans (mul_le_mul_of_nonneg_right h.field hM)
  have h₂ : 2*(rate k*x) ≤ r.b*M := h₁.trans (mul_le_mul_of_nonneg_right h.unit hM)
  have hj : M ≤ j := (min_le_right ..).trans ((min_le_left ..).trans (sub_le_self _ hL))
  have h₃ : 2*(rate k*x) ≤ j := h₂.trans ((mul_le_of_le_one_left hM h.exponent).trans hj)
  have he : exp (-(2*(rate k*x))) ≤ exp (-(rate k*x))/8 := by
    rw [show -(2*(rate k*x)) = -(rate k*x) + -(rate k*x) by ring,exp_add]
    exact (mul_le_mul_of_nonneg_left (small k hx) (exp_pos _).le).trans_eq (by ring)
  have h₄ := (exp_le_exp.mpr (neg_le_neg hp)).trans he
  have h₅ := (exp_le_exp.mpr (neg_le_neg h₃)).trans he
  have h₆ : exp (-r.b*M)^2 ≤ exp (-(rate k*x))/8 := by
    rw [sq,← exp_add]
    exact (exp_le_exp.mpr (by linarith only [h₂,mul_nonneg (rate_pos k).le hx₀])).trans he
  refine ⟨⟨ht,⟨exp_pos _,(small k hx).trans (by norm_num)⟩,?_,?_,?_,?_⟩,
    h₄.trans (by linarith only [exp_pos (-(rate k*x))])⟩
  · change 1 ≤ exp (-(rate k*x)) * exp (r.b_f*M)
    rw [← exp_add]
    exact one_le_exp (by linarith only [h₁,mul_nonneg (rate_pos k).le hx₀])
  · rw [← exp_add,neg_add_cancel,exp_zero]
  · change 0 < exp (-r.b*M)^2
    positivity
  change 4*(exp (-r.b*M)^2 + exp (-(j:ℝ))) ≤ exp (-(rate k*x))
  linarith only [h₅,h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit
end
