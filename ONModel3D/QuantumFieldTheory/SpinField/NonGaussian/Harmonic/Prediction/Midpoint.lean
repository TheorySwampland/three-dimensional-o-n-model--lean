module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Family

/-! Apply the separated Cauchy inequality at an integer midpoint. The two factors can come from different families with different near prices. -/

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

variable {Y : Site → (Configuration S → ℝ) → Prop}

theorem midpoint_sq (hμ : IsReflectionPositiveState μ)
    (hF : IsLocalL2 μ (Metric.closedBall x r) F) (hH : IsLocalL2 μ (Metric.closedBall y r) H)
    (i : Fin 3) (hd : (2:ℤ)*r ≤ |x i - y i|) :
    covariance F H μ ^ 2 ≤ (axis i).reflectedCov μ (x i + y i) F *
      (axis i).reflectedCov μ (x i + y i) H := by
  rcases le_total (x i) (y i) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hd
    rw [covariance_comm,mul_comm]
    exact (axis i).covariance_sq_le_of_separated hμ _
      (by rw [Normal.axis_ht]; exact_mod_cast (show x i + y i + 2*(r:ℤ) ≤ 2*y i by omega))
      (by rw [Normal.axis_ht]; exact_mod_cast (show 2*x i + 2*(r:ℤ) ≤ x i+y i by omega)) hH hF
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
  exact (axis i).covariance_sq_le_of_separated hμ _
    (by rw [Normal.axis_ht]; exact_mod_cast (show x i + y i + 2*(r:ℤ) ≤ 2*x i by omega))
    (by rw [Normal.axis_ht]; exact_mod_cast (show 2*y i + 2*(r:ℤ) ≤ x i+y i by omega)) hF hH

theorem Cap.cross (hc : Cap μ X d M) (hg : Cap μ Y d C)
    (h : Family μ r X) (g : Family μ r Y)
    (hr : 2*r ≤ d) (hF : X x F) (hH : Y y H) (hxy : (d:ℝ) ≤ dist x y) :
    |covariance F H μ| ≤ Real.sqrt (M*C) := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord x y
  have hd : (d:ℤ) ≤ |x i-y i| := by rw [hi] at hxy; exact_mod_cast hxy
  have ha := hc.translated h hr hF i (u := x i + y i) (by
    rw [Normal.axis_ht,show x i+y i-2*x i = -(x i-y i) by ring,abs_neg]; exact hd)
  have hb := hg.translated g hr hH i (u := x i + y i) (by
    rw [Normal.axis_ht,show x i+y i-2*y i = x i-y i by ring]; exact hd)
  have hl : (2:ℤ)*r ≤ d := by exact_mod_cast hr
  exact Real.abs_le_sqrt ((midpoint_sq h.reflection (h.localize hF) (g.localize hH) i
    (hl.trans hd)).trans (mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)))

theorem Cap.distance (hc : Cap μ X d M) (h : Family μ r X)
    (hr : 2*r ≤ d) (hn : 0 ≤ M) (hF : X x F) (hG : X y G)
    (hxy : (d:ℝ) ≤ dist x y) : |covariance F G μ| ≤ M :=
  (hc.cross hc h h hr hF hG hxy).trans_eq (Real.sqrt_mul_self hn)

theorem Cap.image (hc : Cap μ X d M) (h : Family μ r X)
    (hr : 2*r ≤ d) (hn : 0 ≤ M) (hF : X x F) (hn' : Direction n) {u : ℤ}
    (hu : (d:ℤ) ≤ |u - n.ht x|) :
    n.reflectedCov μ u F ≤ M := by
  refine (le_abs_self _).trans (hc.distance h hr hn hF (h.mirror hF hn' u) ?_)
  rw [n.dist_mirror]
  exact_mod_cast hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
