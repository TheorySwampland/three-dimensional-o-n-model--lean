module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Window.Basic

/-! Pass the contraction through the first magnetic test. The coefficients
multiplying Newton kernels need not converge, only remain bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n R L : ℕ} {φ : Space → ℝ} {p : Fin n → Space}
  {A : ℕ → Fin n → ℝ} {F : ℕ → Site → ℝ}

def integrate (L R : ℕ) (φ : Space → ℝ) (F : Site → ℝ) :=
  ∑ x ∈ box (L*R), φ (point R x) / (R:ℝ)^3 * F x

theorem integrate_eq (L R : ℕ) (φ : Space → ℝ) (F : Site → ℝ) :
    integrate L R φ F = ∑ x ∈ (sample R L φ).support, sample R L φ x * F x :=
  (sample_sum (fun x r => r * F x) (fun _ => zero_mul _)).symm

theorem Window.vanish (h : Window L φ)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, ∀ x ∈ (sample R L φ).support, |F R x| ≤ C)
    (ht : ∀ᵐ y : Space, y ∈ tsupport φ → Tendsto (fun R => F R (corner R y)) atTop (𝓝 0)) :
    Tendsto (fun R => integrate L R φ (F R)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hw⟩ := h.mass
  obtain ⟨K,hK,hφ⟩ := h.bound
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have ht' : ∀ᵐ y : Space, y ∈ tsupport φ → ∀ᶠ R in atTop, |F R (corner R y)| ≤ η / (4 * B) := by
    filter_upwards [ht] with y hy hy'
    exact (hy hy').abs.eventually_le_const (by rw [abs_zero]; positivity)
  filter_upwards [excess_sum (by positivity) hB hK hφ hw hb ht'] with R hR
  rw [Real.dist_eq,sub_zero,integrate_eq]
  exact hR.trans_lt (by field_simp; linarith)

theorem integrate_error (L R : ℕ) (φ : Space → ℝ) (F : Site → ℝ) (p : Fin n → Space)
    (A : Fin n → ℝ) :
    integrate L R φ (fun x => F x - ∑ k, ‖point R x - p k‖⁻¹ * A k) =
      integrate L R φ F - ∑ k, integrate L R φ (fun x => ‖point R x - p k‖⁻¹) * A k := by
  simp only [integrate,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (s := box (L*R))]

theorem Window.transfer (h : Window L φ) (hp : ∀ k, p k ∉ tsupport φ)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, ∀ x ∈ (sample R L φ).support, |F R x| ≤ C)
    (hA : ∃ B : ℝ, 0 < B ∧ ∀ᶠ R in atTop, ∀ k, |A R k| ≤ B)
    {d : ℝ} (hd : 0 < d) (hs : ∀ y ∈ tsupport φ, ∀ k, d ≤ ‖y - p k‖)
    (ht : ∀ᵐ y : Space, Tendsto (fun R => F R (corner R y) -
      ∑ k, ‖y - p k‖⁻¹ * A R k) atTop (𝓝 0)) :
    Tendsto (fun R => integrate L R φ (F R) - ∑ k, newton φ (node R (p k)) * A R k)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,h1⟩ := hb
  obtain ⟨B,hB,h2⟩ := hA
  let G (R : ℕ) (x : Site) := F R x - ∑ k, ‖point R x - p k‖⁻¹ * A R k
  have h3 : Tendsto (fun R => integrate L R φ (G R)) atTop (𝓝 0) := by
    refine h.vanish ⟨C + n * (d⁻¹ * B),by positivity,?_⟩ ?_
    · filter_upwards [h1,h2] with R hF hA x hx
      refine (abs_sub _ _).trans (add_le_add (hF _ hx) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      conv_rhs => rw [← Fintype.card_fin n,← Finset.card_univ,← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact mul_le_mul (by simpa only [one_div] using
        one_div_le_one_div_of_le hd (hs _ (sample_support hx).2 k)) (hA k) (abs_nonneg _) (by positivity)
    · filter_upwards [ht] with y hy hy'
      have h4 (k : Fin n) : Tendsto
          (fun R => A R k * (‖y - p k‖⁻¹ - ‖node R y - p k‖⁻¹)) atTop (𝓝 0) := by
        have hn := ((node_limit y).sub_const (p k)).norm.inv₀ (hd.trans_le (hs y hy' k)).ne'
        exact tendsto_mul_zero (b := B) (h2.mono fun R hR => hR k)
          (by simpa only [sub_self] using hn.const_sub ‖y - p k‖⁻¹)
      have h5 := hy.add (tendsto_finsetSum Finset.univ fun k _ => h4 k)
      simp only [Finset.sum_const_zero,add_zero,sub_mul,Finset.sum_sub_distrib,mul_comm (A _ _)] at h5
      exact h5.congr fun R => by dsimp only [G,node]; ring
  have h4 (k : Fin n) : Tendsto (fun R =>
      (integrate L R φ (fun x => ‖point R x - p k‖⁻¹) - newton φ (node R (p k))) * A R k)
      atTop (𝓝 0) := by
    have ht := (h.potential (hp k)).sub
      (((Hit.continuous_newton h.1 h.2.1).tendsto (p k)).comp (node_limit (p k)))
    rw [sub_self] at ht
    exact (tendsto_mul_zero (f := fun R => A R k) (b := B)
      (h2.mono fun R hR => hR k) ht).congr fun _ => mul_comm _ _
  have h5 := h3.add (tendsto_finsetSum Finset.univ fun k _ => h4 k)
  simp only [Finset.sum_const_zero,add_zero,G,integrate_error,sub_mul,Finset.sum_sub_distrib] at h5
  exact h5.congr fun R => by ring


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
