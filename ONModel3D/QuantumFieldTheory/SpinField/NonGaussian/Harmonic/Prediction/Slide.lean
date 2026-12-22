module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Tangent

/-! Slide two tangent increments across the midpoint plane. Each increment is measured at the actual height of the intervening gap. -/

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

theorem slide_right (hμ : IsReflectionPositiveState μ)
    (hF : Slab μ n d F) (hG : Slab μ n d G)
    (hD : d ≤ D) (hz : n.ht z = 2*D) :
    2 * |covariance F (shift z G) μ| ≤
      n.reflectedCov μ D F + n.reflectedCov μ (-(D:ℤ)) G := by
  obtain ⟨A,hA,hf,ha⟩ := hF
  obtain ⟨B,hB,hg,hb⟩ := hG
  have hl (x : Site) (hx : x ∈ A) : n.ht x ≤ D := by
    have := abs_le.mp (hf x hx)
    omega
  have hr : ∀ y ∈ (z + ·) '' B, (D:ℤ) ≤ n.ht y := by
    rintro _ ⟨x,hx,rfl⟩
    rw [map_add,hz]
    have := abs_le.mp (hg x hx)
    omega
  refine (n.two_abs_cov_le hμ D hA hl (hB.image _) hr ha (hb.shift_image hμ z)).trans_eq ?_
  rw [n.reflectedCov_shift hμ _ _ hb.memLp,hz,show (D:ℤ)-2*D = -D by ring]

theorem Cap.slide_right (hc : Cap μ X d M) (h : Family μ r X)
    (hr : 2*r ≤ d) (hn : 0 ≤ M) (hF : X 0 F) (hG : X 0 G)
    (hij : i ≠ j) (ht : t ≤ d) (hD : 4*d ≤ D) (hz : (axis i).ht z = 2*D) :
    |covariance (incr (t • (axis j).v) F) (shift z (incr (t • (axis j).v) G)) μ| ≤
      (t:ℝ)^2 * (2/(d:ℝ)^2 * M) := by
  have hv : (axis i).ht (t • (axis j).v) = 0 := by simp [hij]
  have hs := Prediction.slide_right h.reflection
    (((h.localize hF).slab (axis i) hr).incr_tangent h.reflection hv)
    (((h.localize hG).slab (axis i) hr).incr_tangent h.reflection hv)
    (by omega : d ≤ D) hz
  have he : (axis i).reflect 0 (incr (t • (axis j).v) G) =
      incr (t • (axis j).v) ((axis i).reflect 0 G) := by
    unfold incr
    change (axis i).reflect 0 (shift _ G) - _ = _
    rw [Normal.reflect_shift,hv,sub_zero]
    rfl
  rw [← Normal.reflectedCov_reflect_zero _ h.reflection _
    (mem_incr h.reflection _ (h.localize hG).memLp),he] at hs
  have h₁ := hc.tangent h hr hn hF hij ht hD
  have h₂ := hc.tangent h hr hn (h.reverse hG i) hij ht hD
  linarith only [hs,h₁,h₂]

theorem Cap.slide (hc : Cap μ X d M) (h : Family μ r X)
    (hr : 2*r ≤ d) (hn : 0 ≤ M) (hF : X 0 F) (hG : X 0 G)
    (hij : i ≠ j) (ht : t ≤ d) (hD : 4*d ≤ D) (hz : |z i| = (D:ℤ)) :
    |covariance (incr (t • (axis j).v) F) (shift z (incr (t • (axis j).v) G)) μ| ≤
      (t:ℝ)^2 * (2/(d:ℝ)^2 * M) := by
  rcases le_total 0 (z i) with hp|hp
  · rw [abs_of_nonneg hp] at hz
    exact hc.slide_right h hr hn hF hG hij ht hD (by rw [Normal.axis_ht,hz])
  rw [abs_of_nonpos hp] at hz
  rw [reverse_shift h.reflection (mem_incr h.reflection _ (h.localize hG).memLp)
    (mem_incr h.reflection _ (h.localize hF).memLp)]
  exact hc.slide_right h hr hn hG hF hij ht hD (by rw [Normal.axis_ht,Pi.neg_apply,hz])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
