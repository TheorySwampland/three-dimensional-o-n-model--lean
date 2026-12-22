module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Midpoint

/-! Use centered curvature at separated levels. Only the reflected price at the smaller distance enters, even when the variance on the original support is large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction

open MeasureTheory ProbabilityTheory QFTInfra.LatticeMaximalCorrelation
open Normal (axis diag)
open scoped Topology
variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsProbabilityMeasure μ] {F G H : Configuration S → ℝ} {n : Normal}
    {a b x y z : QFTInfra.LatticeMaximalCorrelation.Site}
    {d r l J t N D : ℕ} {i j k : Fin 3} {M C K : ℝ}
    {X : QFTInfra.LatticeMaximalCorrelation.Site → (Configuration S → ℝ) → Prop}

omit [IsProbabilityMeasure μ] in
theorem reverse_shift (hμ : IsReflectionPositiveState μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (z : Site) :
    covariance G (shift z F) μ = covariance F (shift (-z) G) μ := by
  have he := cov_shift hμ (-z) hG (mem_shift hμ z hF)
  rw [shift_shift,neg_add_cancel,shift_zero,covariance_comm] at he
  exact he.symm

theorem Cap.curve (hc : Cap μ X d M) (h : Family μ r X)
    (hr : 2*r ≤ d) (hn : 0 ≤ M) (hF : X x F) (hG : X y G)
    (hn' : Direction n) (ht : t ≤ J)
    (hgap : 2 * ((d:ℤ)+J) ≤ n.ht y - n.ht x) :
    |covariance F (shift (-(t • n.v)) G) μ - 2 * covariance F G μ +
      covariance F (shift (t • n.v) G) μ| ≤ (t:ℝ)^2 / (J:ℝ)^2 * M := by
  let u : ℤ := n.ht x + d + 2 * J
  let H := n.reflect (u-J) F
  let z := n.mirror (u-J) x
  have hH : X z H := h.mirror hF hn' _
  have hy : u + d ≤ n.ht y := by unfold u; omega
  have hz : u + d ≤ n.ht z := by unfold z; rw [n.ht_mirror]; unfold u; omega
  have hs (p : Site) (hp : u+d ≤ n.ht p) :
      Metric.closedBall p (r:ℝ) ⊆ {w | u ≤ n.ht w} :=
    n.closedBall_subset_upper (by exact_mod_cast (show u+2*(r:ℤ) ≤ n.ht p by omega))
  have bound (p : Site) (hp : u+d ≤ n.ht p) {A : Configuration S → ℝ} (hA : X p A) :
      n.pair μ u A A 0 ∈ Set.Icc 0 M := by
    refine ⟨n.pair_nonneg h.reflection (site_closedBall_finite _ r) (hs p hp)
      (h.localize hA) 0,?_⟩
    rw [Normal.pair,Nat.cast_zero,sub_zero]
    exact hc.image h hr hn hA hn' (u := u) (by exact le_trans (by omega) (neg_le_abs _))
  have h₁ := bound _ hy hG
  have h₂ := bound _ hz hH
  have hb := (Real.sqrt_le_sqrt (mul_le_mul h₁.2 h₂.2 h₂.1 hn)).trans_eq (Real.sqrt_mul_self hn)
  have he (a : ℕ) : n.pair μ u G H a = covariance F (shift (-(((J:ℤ)-a) • n.v)) G) μ := by
    change covariance G (n.reflect (u-a) (n.reflect (u-J) F)) μ = _
    rw [Normal.reflect_reflect,show u-a-(u-J) = (J:ℤ)-a by ring]
    exact reverse_shift h.reflection (h.localize hF).memLp (h.localize hG).memLp _
  have hu := n.pair_centered_strong h.reflection (site_closedBall_finite _ r) (hs y hy)
    (site_closedBall_finite _ r) (hs z hz) (h.localize hG) (h.localize hH) J t ht
  rw [he,he,he,Nat.cast_sub ht,sub_sub_cancel,sub_self,zero_smul,neg_zero,shift_zero,
    Nat.cast_add,show (J:ℤ)-(J+t) = -t by ring,neg_smul,neg_neg,natCast_zsmul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hb (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
