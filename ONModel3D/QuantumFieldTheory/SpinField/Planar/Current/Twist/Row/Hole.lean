module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorOrder
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! Removing the magnetic field in one box. The log partition loss
is bounded by the cost of the removed field times the magnetization,
uniformly in the whole table of remaining radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open OrderedPhase.Radial Critical.AxialComparison
open FixedCenter.Large.Plane (charge)

variable {V E : Type} [Fintype V] [Fintype E]

private theorem entropy {A B : E → ℝ} (q : E → XY.Charge V) (ha : 0 ≤ A) (hb : A ≤ B) :
    XY.partition q A 1 ≤ XY.partition q B 1 ∧
      XY.partition q B 1 ≤ Real.exp (∑ e, (B e-A e) * XY.fourier q B (q e)) *
        XY.partition q A 1 := by
  have hd := sub_nonneg.mpr hb
  let F := fun s => Real.log (XY.partition q (vary A (B-A) s) 1)
  let K := ∑ e, (B e-A e) * XY.fourier q B (q e)
  have hl : F 0 ≤ F 1 := by
    refine compare_endpoints (rotor_log_partition_deriv q A (B-A)) (fun s hs => ?_)
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hd e)
      (rotorExpectation_nonneg q (vary_nonneg ha hd hs.1) _)
  have hu := compare_endpoints (fun s => ((hasDerivAt_id' s).mul_const K).sub
    (rotor_log_partition_deriv q A (B-A) s)) (by
      intro s hs
      rw [one_mul]
      refine sub_nonneg.mpr (Finset.sum_le_sum (fun e _ => ?_))
      rw [XY.fourier_eq]
      refine mul_le_mul_of_nonneg_left (rotorExpectation_mono q (vary_nonneg ha hd hs.1) ?_ _) (hd e)
      intro i
      exact (add_le_add le_rfl (mul_le_of_le_one_left (hd i) hs.2)).trans_eq (add_sub_cancel _ _))
  simp only [F, K, Pi.sub_apply, zero_mul, one_mul, vary_zero, vary_one_sub] at hu hl
  refine ⟨(Real.log_le_log_iff (XY.partition_pos _ _ _) (XY.partition_pos _ _ _)).mp hl, ?_⟩
  rw [← Real.log_le_log_iff (XY.partition_pos _ _ _) (mul_pos (Real.exp_pos _) (XY.partition_pos _ _ _)),
    Real.log_mul (Real.exp_pos _).ne' (XY.partition_pos _ _ _).ne', Real.log_exp]
  linarith only [hu]

variable [DecidableEq V] (R : Rotor V E) (A : Finset V)

def hole : Rotor V E where
  u := R.u
  v := R.v
  J := R.J
  f x := if x ∈ A then 0 else R.f x
  off := R.off
  ferro := R.ferro
  field x := ite_nonneg le_rfl (R.field x)

omit [Fintype V] [Fintype E] in
theorem hole_rate (q : V → ℝ) : ((hole R A).weaken q).rate ≤ (R.weaken q).rate := by
  rintro (e|x)
  · exact le_rfl
  change (if x ∈ A then 0 else R.f x) * Real.sqrt (q x) ≤ R.f x * Real.sqrt (q x)
  exact mul_le_mul_of_nonneg_right (by split; exact R.field x; exact le_rfl) (Real.sqrt_nonneg _)

omit [DecidableEq V] in
theorem moment_le {q : V → ℝ} (hq : q ≤ 1) (x : V) :
    (R.weaken q).moment x 1 ≤ R.moment x 1 := by
  have he := R.graph.weaken_mono (Rotor.extend_mono hq)
  rw [R.rate_weaken, Rotor.extend_one, NonGaussian.Bridge.Graph.weaken_one] at he
  exact FixedCenter.Four.Word.fourier_mono (charge R.u R.v)
    (R.weaken q).rate_nonneg he _

theorem hole_Z (q : V → ℝ) : (hole R A).Z q ≤ R.Z q := by
  rw [Rotor.Z, Rotor.Z, Rotor.vacuum_relative, Rotor.vacuum_relative]
  exact (entropy (charge R.u R.v) ((hole R A).weaken q).rate_nonneg (hole_rate R A q)).1

theorem fill_Z {q : V → ℝ} (hq : q ≤ 1) :
    R.Z q ≤ Real.exp (∑ x ∈ A, R.f x * R.moment x 1) * (hole R A).Z q := by
  rw [Rotor.Z,Rotor.Z,Rotor.vacuum_relative,Rotor.vacuum_relative]
  have hu := (entropy (charge R.u R.v) ((hole R A).weaken q).rate_nonneg (hole_rate R A q)).2
  refine hu.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (XY.partition_pos _ _ _).le)
  rw [Fintype.sum_sum_type]
  have he (e : E) : (R.weaken q).rate (.inl e) - ((hole R A).weaken q).rate (.inl e) = 0 :=
    sub_self _
  simp only [he,zero_mul,Finset.sum_const_zero,zero_add]
  have hf : (Finset.univ.filter fun x => x ∈ A) = A := by simp
  conv_rhs => rw [← hf, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ => ?_
  change (R.f x * Real.sqrt (q x) - (if x ∈ A then 0 else R.f x) * Real.sqrt (q x)) *
      (R.weaken q).read (XY.evaluation x) ≤ _
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx,ite_eq_left hx,zero_mul,sub_zero]
    have hm := moment_le R hq x
    rw [Rotor.moment, pow_one] at hm
    exact mul_le_mul (mul_le_of_le_one_right (R.field x) (Real.sqrt_le_one.mpr (hq x))) hm
      ((R.weaken q).read_nonneg _) (R.field x)
  simp [hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
end
