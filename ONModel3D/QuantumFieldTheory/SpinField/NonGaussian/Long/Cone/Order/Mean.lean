module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Read
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Real parts of finite source polynomials on the weakened graph. A complex multiple of an oriented monomial only sees the real part of its coefficient, and a small source is expanded uniformly on the compact spin space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Prediction Bridge.Chain.Projection
open StatisticalMechanics.LeeYang (mean)
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity (mean_add mean_sub mean_const_mul mean_neg mean_const mean_le)
open scoped Topology
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q v d : I → ℝ} {x : I}

/-- The expectation of a real part. -/
def average (q : I → ℝ) (Φ : (I → Circle) → ℂ) : ℝ :=
  mean (LY.energy g q) fun σ => (Φ (XY.points I σ)).re

variable {Φ Ψ : (I → Circle) → ℂ}

omit [Fintype I] [DecidableEq I] in
theorem continuous_read (hΦ : Continuous Φ) :
    Continuous fun σ : I → Spin 2 => (Φ (XY.points I σ)).re :=
  Complex.continuous_re.comp (hΦ.comp (XY.points I).continuous)

omit [DecidableEq I] in
theorem average_add (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    average g q (fun z => Φ z + Ψ z) = average g q Φ + average g q Ψ :=
  mean_add _ (continuous_read hΦ) (continuous_read hΨ) (LY.admits g q).1

omit [DecidableEq I] in
theorem average_real (c : ℝ) (Φ : (I → Circle) → ℂ) :
    average g q (fun z => (c:ℂ) * Φ z) = c * average g q Φ := by
  simp only [average,Complex.re_ofReal_mul]
  exact mean_const_mul ..

omit [DecidableEq I] in
theorem average_sum {K : Type*} (T : Finset K) {Φ : K → (I → Circle) → ℂ}
    (hΦ : ∀ k, Continuous (Φ k)) :
    average g q (fun z => ∑ k ∈ T, Φ k z) = ∑ k ∈ T, average g q (Φ k) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mean_const (LY.admits g q).1 0
  | insert k T hk ih =>
    simp only [Finset.sum_insert hk]
    rw [average_add g (hΦ k) (continuous_finsetSum _ fun k _ => hΦ k),ih]

omit [DecidableEq I] in
theorem average_abs (hΦ : Continuous Φ) {C : ℝ} (h : ∀ z, ‖Φ z‖ ≤ C) :
    |average g q Φ| ≤ C := by
  have hc := continuous_read hΦ
  have hH := (LY.admits g q).1
  refine abs_le.mpr ⟨?_,mean_le hH hc fun σ => (Complex.re_le_norm _).trans (h _)⟩
  have hn := mean_le hH hc.neg (M := C) fun σ =>
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (h _)
  have he := mean_neg (LY.energy g q) fun σ => (Φ (XY.points I σ)).re
  exact neg_le.mpr (he ▸ hn)

omit [DecidableEq I] in
/-- A complex multiple of one oriented monomial. -/
theorem average_term (c : ℂ) (p n : I → ℕ) :
    average g q (fun z => c * Clone.term q p n z) = c.re * Sector.residual g q p n := by
  have hr := LY.moment_eq g q p n
  have hi := Probe.imaginary g 0 q p n 0
  simp only [pow_zero,one_mul] at hi
  have hc : Continuous fun σ : I → Spin 2 =>
      Clone.term q p n (XY.points I σ) :=
    (Clone.term q p n).continuous.comp (XY.points I).continuous
  simp only [average,Complex.mul_re]
  refine (mean_sub (LY.energy g q)
    (F := fun σ => c.re * (Clone.term q p n (XY.points I σ)).re)
    (G := fun σ => c.im * (Clone.term q p n (XY.points I σ)).im)
    (continuous_const.mul (Complex.continuous_re.comp hc))
    (continuous_const.mul (Complex.continuous_im.comp hc)) (LY.admits g q).1).trans ?_
  rw [mean_const_mul,mean_const_mul,hi,mul_zero,sub_zero,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
