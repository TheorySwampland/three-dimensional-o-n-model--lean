module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Even characters of the boundary spin and the two signs of one pin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory
open scoped Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {S T : Finset I} {x y : E → I} {J : E → ℝ}
    {F G W : (I → Circle) → ℝ} {β M : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem graph_neg (x y : E → I) (J : E → ℝ) (z : I → Circle) :
    graphWeight x y J (-z) = graphWeight x y J z := by
  simp [graphWeight, div_eq_mul_inv]

omit [Fintype I] [DecidableEq I] in
theorem graph_inv (x y : E → I) (J : E → ℝ) (z : I → Circle) :
    graphWeight x y J z⁻¹ = graphWeight x y J z := by
  unfold graphWeight
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  simp only [Pi.inv_apply, inv_div_inv, XY.real_div]
  ring

omit [DecidableEq I] in
private theorem imag_zero (h : ∀ z, F z⁻¹ = F z) (p : XY.Charge I) :
    (∫ z, F z * XY.im (p z) ∂XY.product I) = 0 := by
  have he := integral_inv_eq_self (fun z => F z * XY.im (p z)) (XY.product I)
  simp only [h, map_inv, XY.im, Circle.coe_inv_eq_conj, Complex.conj_im, mul_neg,
    integral_neg] at he
  exact neg_eq_self.mp he

omit [Fintype I] [DecidableEq I] in
private theorem halves (p : XY.Charge I) : p (-1) = 1 ∨ p (-1) = -1 := by
  have h : ((p (-1) : Circle) : ℂ)^2 = 1 := by
    rw [sq, ← Circle.coe_mul, ← map_mul]
    simp
  rcases sq_eq_one_iff.mp h with h | h
  · exact .inl (Circle.ext (by simpa using h))
  · exact .inr (Circle.ext (by simpa using h))

omit [Fintype I] [DecidableEq I] in
private theorem neg_as_mul (z : I → Circle) : (-1 : I → Circle) * z = -z := by
  funext i
  simp

omit [DecidableEq I] in
theorem change_sign (M : (I → Circle) → ℝ) :
    (∫ z, M (-z) ∂XY.product I) = ∫ z, M z ∂XY.product I := by
  simpa only [neg_as_mul] using integral_mul_left_eq_self M (-1) (μ := XY.product I)

omit [DecidableEq I] in
private theorem real_zero (h : ∀ z, F (-z) = F z)
    {p : XY.Charge I} (hp : p (-1) = -1) :
    (∫ z, F z * XY.re (p z) ∂XY.product I) = 0 := by
  have hh (z) : XY.re (p (-z)) = -XY.re (p z) := by
    rw [← neg_as_mul, map_mul, hp, neg_one_mul]
    simp [XY.re]
  have he := change_sign fun z => F z * XY.re (p z)
  simp only [h, hh, mul_neg, integral_neg] at he
  exact neg_eq_self.mp he

def deviation (S : Finset I) (W : (I → Circle) → ℝ) (z : I → Circle) :=
  (pinnedWeight S W z + pinnedWeight S W (-z))/2 - marginal S W 1 * W z

theorem continuous_deviation (S : Finset I) (hW : Continuous W) :
    Continuous (deviation S W) :=
  (((continuous_pinnedWeight S hW).add
    ((continuous_pinnedWeight S hW).comp continuous_neg)).div_const _).sub
    (hW.const_mul _)

private theorem deviation_value (hW : Continuous W)
    {p : XY.Charge I} (hp : p (-1) = 1) (S : Finset I) :
    (∫ z, deviation S W z * XY.re (p z) ∂XY.product I) =
      (∫ z, pinnedWeight S W z * XY.re (p z) ∂XY.product I) -
        marginal S W 1 * ∫ z, W z * XY.re (p z) ∂XY.product I := by
  let R z := XY.re (p z)
  let A := pinnedWeight S W
  have ha : Continuous A := continuous_pinnedWeight S hW
  have hr : Continuous R := XY.continuous_re.comp (map_continuous p)
  have he (z) : R (-z) = R z := by unfold R; rw [← neg_as_mul, map_mul, hp, one_mul]
  have hi : Integrable (fun z => A z * R z) (XY.product I) :=
    (ha.mul hr).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun z => A (-z) * R (-z)) (XY.product I) :=
    ((ha.mul hr).comp continuous_neg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (fun z => W z * R z) (XY.product I) :=
    (hW.mul hr).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu (z) : deviation S W z * XY.re (p z) =
      (A z * R z + A (-z) * R (-z))/2 - marginal S W 1 * (W z * R z) := by
    rw [he]
    unfold deviation A R
    ring
  simp only [hu]
  erw [integral_sub ((hi.add hj).div_const _) (hk.const_mul _), integral_div,
    integral_add hi hj, integral_const_mul, change_sign (fun z => A z * R z)]
  change (_ + _) / 2 - _ = _ - _
  rw [add_self_div_two]

theorem paired_centered (hβ : 0 ≤ β) (hJ : 0 ≤ J) (hd : Disjoint S T)
    (hF : Continuous F) (hf : DependsOn F (S : Set I))
    (he : ∀ z, F (-z) = F z) (hi : ∀ z, F z⁻¹ = F z) (hm : ∀ z, |F z| ≤ M) :
    let W := graphWeight x y J
    let m := marginal S W 1
    m^2 * coupled T β (centeredWeight F W) (centeredWeight F W) ≤
      (2*M)^2 * coupled T β (deviation S W) (deviation S W) := by
  intro W m
  have hw : Continuous W := continuous_graphWeight _ _ _
  have hp : 0 < m := marginal_pos S hw (graphWeight_pos _ _ _) 1
  let P (z) := m * centeredWeight F W z
  let Q (z) := 2*M * deviation S W z
  have hd' : ∀ p : XY.Charge I, DependsOn p (T : Set I) →
      |∫ z, P z * XY.re (p z) ∂XY.product I| ≤ ∫ z, Q z * XY.re (p z) ∂XY.product I := by
    intro p h
    rcases halves p with h₁ | h₁
    · simp only [P, Q, mul_assoc, integral_const_mul, abs_mul, abs_of_pos hp,
        deviation_value hw h₁]
      rw [← mul_assoc (2 : ℝ) M]
      exact centered_pin_le (x := x) (y := y) hJ hF hf hm hd h
    · have hP (z) : P (-z) = P z := by simp only [P, centeredWeight, he, W, graph_neg]
      have hQ (z) : Q (-z) = Q z := by
        simp only [Q, deviation, W, neg_neg, graph_neg, add_comm]
      rw [real_zero hP h₁, real_zero hQ h₁, abs_zero]
  have hi' (z) : P z⁻¹ = P z := by simp only [P, centeredWeight, W, hi, graph_inv]
  have hh := coupled_le hβ ((continuous_centeredWeight hF hw).const_mul m)
    ((continuous_deviation S hw).const_mul (2*M)) hd' (imag_zero hi')
  have hc (c : ℝ) (R : (I → Circle) → ℝ) :
      coupled T β (fun z => c * R z) (fun z => c * R z) = c^2 * coupled T β R R := by
    rw [coupled, coupled, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => by ring)
  rwa [hc, hc] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even
end
