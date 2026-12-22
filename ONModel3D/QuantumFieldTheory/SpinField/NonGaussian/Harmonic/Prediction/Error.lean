module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Secant

/-! At a mesh of eight near lengths, transverse averaging costs at most one quarter of the current rate. The side of the square is a fixed fraction of the comparison distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction

open MeasureTheory ProbabilityTheory QFTInfra.LatticeMaximalCorrelation
open QFTInfra.LatticeMaximalCorrelation.Normal (axis diag)
open Filter
open scoped Topology
variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsProbabilityMeasure μ] {F G H : Configuration S → ℝ} {n : QFTInfra.LatticeMaximalCorrelation.Normal}
    {a b x y z : QFTInfra.LatticeMaximalCorrelation.Site}
    {d r l J t N D : ℕ} {i j k : Fin 3} {M C K : ℝ}
    {X : QFTInfra.LatticeMaximalCorrelation.Site → (Configuration S → ℝ) → Prop}

theorem Rate.plane_loss (hc : Rate μ X l M) (h : Family μ r X)
    (hr : 2*r ≤ l) (hl : 0 < l) (hm : 0 ≤ M)
    (hF : X 0 F) (hij : i ≠ j) (hik : i ≠ k)
    (hN : 0 < N) (hD : 256*l*N ≤ D) (hU : D ≤ 512*l*N) :
    (axis i).reflectedCov μ D F - (axis i).reflectedCov μ D (plane l N j k F)
      ≤ M*l/D / 4 := by
  let d := 64*l*N
  have hld : l ≤ d := le_trans (by omega : l ≤ 64*l) (Nat.le_mul_of_pos_right _ hN)
  have hn : 4*d ≤ D := by
    unfold d
    rwa [show 4*(64*l*N) = 256*l*N by ring]
  have hm' : 0 ≤ M*l/d := by positivity
  have hh (b : Fin 3) (hb : i ≠ b) (t : ℕ) (ht : t < N) :
      (axis i).reflectedCov μ D (incr (t • step l b) F) ≤
        (t:ℝ)^2 * ((8*(l:ℝ))^2 * (2/(d:ℝ)^2 * (M*l/d))) := by
    have hu : t * (8*l) ≤ d := by
      rw [mul_comm]
      exact Nat.mul_le_mul (by omega : 8*l ≤ 64*l) ht.le
    rw [step,← mul_smul]
    refine ((hc d hld).tangent h (hr.trans hld) hm' hF hb hu hn).trans_eq ?_
    push_cast
    ring
  have h₁ := ((h.localize hF).slab (axis i) hr).plane_loss h.reflection
    (show l ≤ D by omega) (step_zero l hij) (step_zero l hik) hN (hh j hij) (hh k hik)
  refine h₁.trans ((mul_le_mul_of_nonneg_right
    (by linarith only [sq_nonneg (N:ℝ)] : ((N:ℝ)^2-1)/6 ≤ (N:ℝ)^2) (by positivity)).trans ?_)
  have hn' : 0 < d := hl.trans_le hld
  have h₂ : (N:ℝ)^2 * ((8*(l:ℝ))^2 * (2/(d:ℝ)^2 * (M*l/d))) = M*l/d/32 := by
    unfold d
    push_cast
    field_simp
    ring
  rw [h₂]
  have h₃ : (D:ℝ) ≤ 8*(d:ℝ) := by
    exact_mod_cast (show D ≤ 8*d by unfold d; rw [show 8*(64*l*N) = 512*l*N by ring]; exact hU)
  have h₀ : 0 < D := by omega
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₃ hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
