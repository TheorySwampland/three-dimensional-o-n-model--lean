module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Quiet
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Mean
import Mathlib.Tactic

/-! Two windows which a box does not read: the Laplacian of a test function on the other side
of a coordinate plane, and the difference of a site and its small collar, steep/capacity.md,
support and harmonicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian continuous_laplacian)
open Tensor (point point_sub corner card_box_le norm_corner_le)
open Chain (sample potential sample_support sample_sum bump collar collar_zero collar_pair)
open Duration (Window)
open Ratio (against)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {φ f : Space → ℝ} {L : ℕ} {b : Fin 3} {e : ℤ} {c c' : ℝ}

theorem zero_of_ball (hs : tsupport f ⊆ Metric.ball 0 L) (x : Space) (hx : (L:ℝ) ≤ ‖x‖) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx.not_gt (mem_ball_zero_iff.mp (hs h))

theorem exists_sup (hf : Continuous f) (hs : tsupport f ⊆ Metric.ball 0 L) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, |f x| ≤ K := by
  obtain ⟨K, hK⟩ := (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space) L) fun x hx => mem_closedBall_zero_iff.mpr
      (not_lt.mp fun h => hx (zero_of_ball hs x h.le))).exists_bound_of_continuous hf
  exact ⟨|K| + 1, by positivity, fun x => (hK x).trans (by linarith [le_abs_self K])⟩

/-- The total weight of a sampled window. -/
theorem sample_weight {K : ℝ} (hK : ∀ x, |f x| ≤ K) (hL : 1 ≤ L) {R : ℕ} (hR : 1 ≤ R) :
    ((sample R L f).sum fun _ r => |r|) ≤ 27 * L ^ 3 * K := by
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  rw [sample_sum _ fun _ => abs_zero]
  have h1 (x : Site) : |f (point R x) / (R:ℝ) ^ 3| ≤ K / (R:ℝ) ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hr 3)]
    exact div_le_div_of_nonneg_right (hK _) (pow_pos hr 3).le
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (pow_pos hr 3)]
  exact (mul_le_mul_of_nonneg_right (card_box_le hL hR) hK0).trans_eq (by ring)

/-- The closed set of points beyond a plane in a ball. -/
def beyond (b : Fin 3) (e : ℤ) (d M : ℝ) : Set Space := {y | (e:ℝ) * y b ≤ d} ∩ Metric.closedBall 0 M

theorem isCompact_beyond (b : Fin 3) (e : ℤ) (d M : ℝ) : IsCompact (beyond b e d M) :=
  (isCompact_closedBall _ _).inter_left (isClosed_le (by fun_prop) continuous_const)

variable (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hq : Combine.Quadratic ν)
include hN h hij hq

/-- The Laplacian of a test function beyond a plane is not read. -/
theorem null_sample (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hL : 1 ≤ L)
    (hs : tsupport φ ⊆ Metric.ball 0 L) (he : e = 1 ∨ e = -1) (hb : ∀ x ∈ tsupport φ, c ≤ e * x b)
    (hcc : c' < c) {η : ℝ} (hη : 0 < η) : ∀ᶠ R : ℕ in atTop, ∀ (A : Finset Site)
      (U : SpinConfiguration N → ℂ), Continuous U → (∀ σ τ, EqOn σ τ (A : Set Site) → U σ = U τ) →
        (∀ x ∈ A, e * point R x b ≤ c') →
          against i j ν U (sample R L (laplacian φ)) ^ 2 ≤ square ν U * (η * axial i j ν R) := by
  have hsl : tsupport (laplacian φ) ⊆ tsupport φ := Chain.tsupport_laplacian φ
  obtain ⟨K, hK0, hK⟩ := exists_sup (continuous_laplacian hφ) (hsl.trans hs)
  refine quiet h hij he (v := fun R => sample R L (laplacian φ)) (c := c) (M := L)
    (B := 27 * L ^ 3 * K) hcc ?_ (fun M' η' hη' => ?_) hη
  · filter_upwards [eventually_ge_atTop 1] with R hR
    refine ⟨sample_weight hK hL hR, fun x hx => ?_⟩
    have h1 := hsl (sample_support hx).2
    exact ⟨(mem_ball_zero_iff.mp (hs h1)).le, hb _ h1⟩
  · filter_upwards [potential_limit hN h hij hq (continuous_laplacian hφ) hL
      (zero_of_ball (hsl.trans hs)) (isCompact_beyond b e ((c + c') / 2) M') hη'] with R h1 z hz hzb
    have h2 := h1 z ⟨hzb, mem_closedBall_zero_iff.mpr hz⟩
    have h3 : φ (point R z) = 0 := image_eq_zero_of_notMem_tsupport fun h4 => by
      have := hb _ h4
      linarith
    rwa [Tensor.integral_laplacian_inv hφ hc, h3, mul_zero, mul_zero, sub_zero] at h2

/-- A site beyond a plane is read like its small collar. -/
theorem null_bump {u : Space} {δ : ℝ} (hδ : 0 < δ) (hL : 1 ≤ L) (hu : ‖u‖ + 2 * δ < L)
    (he : e = 1 ∨ e = -1) (hub : c + 3 / 2 * δ ≤ e * u b) (hcc : c' < c) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ (A : Finset Site) (U : SpinConfiguration N → ℂ), Continuous U →
      (∀ σ τ, EqOn σ τ (A : Set Site) → U σ = U τ) → (∀ x ∈ A, e * point R x b ≤ c') →
        against i j ν U (bump δ u L R) ^ 2 ≤ square ν U * (η * axial i j ν R) := by
  have h6 : |(e:ℝ)| = 1 := by rcases he with rfl | rfl <;> simp
  have hnear (x : Space) (hx : ‖x - u‖ ≤ 3 / 2 * δ) : c ≤ e * x b := by
    have h1 := (Tensor.abs_apply_le (x - u) b).trans hx
    have h2 : |(e:ℝ) * (x b - u b)| ≤ 3 / 2 * δ := by
      rw [abs_mul, h6, one_mul]; simpa using h1
    linarith [(abs_le.mp h2).1]
  obtain ⟨B, hB⟩ := Chain.exists_bump_weight hδ hL u
  let γ := (c - c') / 2
  have hγ : 0 < γ := half_pos (sub_pos.mpr hcc)
  have hgap (x z : Space) (hx : c ≤ e * x b) (hz : (e:ℝ) * z b ≤ (c + c') / 2) : γ ≤ ‖x - z‖ := by
    have h1 := Tensor.abs_apply_le (x - z) b
    have h2 : (e:ℝ) * (x b - z b) ≤ |x b - z b| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, h6, one_mul]
    rw [PiLp.sub_apply] at h1
    simp only [γ]
    linarith
  have hcs := Chain.collar_ball hδ hu
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (2 / δ)
  refine quiet h hij he (v := fun R => bump δ u L R) (c := c) (M := ‖u‖ + 3 / 2 * δ) (B := B) hcc
    ?_ (fun M' η' hη' => ?_) hη
  · filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop 1] with R hR hR1
    have hr : (0:ℝ) < R := by exact_mod_cast hR1
    have h1 : 2 / (R:ℝ) ≤ δ := by
      have h2 : 2 / δ ≤ (R:ℝ) := hR₀.trans (by exact_mod_cast hR)
      rw [div_le_iff₀ hδ] at h2
      rw [div_le_iff₀ hr]
      linarith
    refine ⟨hB R hR1, fun x hx => ?_⟩
    have h2 := Chain.bump_region hδ hR1 h1 hx
    exact ⟨by linarith [norm_le_norm_sub_add (point R x) u], hnear _ h2⟩
  · let M := |M'| + ‖u‖ + 2
    obtain ⟨R₁, hR₁⟩ := exists_nat_ge (max (2 / δ) (8 / (γ ^ 2 * η')))
    filter_upwards [potential_limit hN h hij hq (Chain.continuous_collar hδ u) hL (zero_of_ball hcs)
      (isCompact_beyond b e ((c + c') / 2) M') (half_pos hη'),
      Frame.newtonian hN h hij hq γ M (η' / 4) hγ (by positivity), eventually_ge_atTop R₁,
      eventually_ge_atTop 1] with R h1 h2 hR hR1 z hz hzb
    have hr : (0:ℝ) < R := by exact_mod_cast hR1
    have hRR : max (2 / δ) (8 / (γ ^ 2 * η')) ≤ (R:ℝ) := hR₁.trans (by exact_mod_cast hR)
    have h7 : 2 / (R:ℝ) ≤ δ := by
      have := (le_max_left _ _).trans hRR
      rw [div_le_iff₀ hδ] at this
      rw [div_le_iff₀ hr]
      linarith
    have h8 : 2 / (R:ℝ) * (γ⁻¹ * γ⁻¹) ≤ η' / 4 := by
      have := (le_max_right _ _).trans hRR
      rw [div_le_iff₀ (by positivity)] at this
      rw [← mul_inv, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hg := (Growth.profile h hij).pos R
    have hub' : c ≤ e * u b := by linarith
    have hzu := hgap u _ hub' hzb
    have h3 := h1 z ⟨hzb, mem_closedBall_zero_iff.mpr hz⟩
    have h4 : ∫ x, collar δ (x - u) * ‖x - point R z‖⁻¹ = ‖point R z - u‖⁻¹ := by
      rw [← collar_pair hδ hγ (by
        have h5 := Tensor.abs_apply_le (point R z - u) b
        rw [PiLp.sub_apply, abs_sub_comm] at h5
        have h9 : (e:ℝ) * (u b - point R z b) ≤ |u b - point R z b| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, h6, one_mul]
        linarith : 3 / 2 * δ < ‖point R z - u‖) fun x hx => hgap x _ (hnear x hx) hzb]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases h5 : ‖x - u‖ ≤ 3 / 2 * δ
      · rw [max_eq_right (hgap x _ (hnear x h5) hzb)]
      · rw [collar_zero hδ (not_le.mp h5), zero_mul, zero_mul]
    rw [h4] at h3
    have hc := norm_corner_le hR1 u
    have hcz : γ ≤ ‖point R (corner R u) - point R z‖ :=
      hgap _ _ (hnear _ (by linarith)) hzb
    have h9 := h2 (z - corner R u) (by rw [point_sub, norm_sub_rev]; exact hcz) (by
      rw [point_sub]
      have h10 := norm_sub_le (point R z) (point R (corner R u))
      have h11 := norm_le_norm_sub_add (point R (corner R u)) u
      have h12 : 2 / (R:ℝ) ≤ 2 := div_le_self two_pos.le (by exact_mod_cast hR1)
      simp only [M]
      linarith [le_abs_self M'])
    have h10 : |‖point R (z - corner R u)‖⁻¹ - ‖point R z - u‖⁻¹| ≤ η' / 4 := by
      have h11 : γ ≤ ‖point R z - point R (corner R u)‖ := by rwa [norm_sub_rev]
      have h12 : γ ≤ ‖point R z - u‖ := by rwa [norm_sub_rev]
      rw [point_sub]
      refine (Chain.inv_norm_sub (norm_pos_iff.mp (hγ.trans_le h11))
        (norm_pos_iff.mp (hγ.trans_le h12))).trans (le_trans ?_ h8)
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      gcongr
    have h14 : potential i j ν (bump δ u L R) z = charge i j 1 ν (z - corner R u) -
        potential i j ν (sample R L fun x => collar δ (x - u)) z := by
      rw [potential, bump, Finsupp.sum_sub_index (by intros; ring), Finsupp.sum_single_index (by ring),
        one_mul]
      rfl
    set g := axial i j ν R
    set t := ‖point R z - u‖⁻¹
    set s := charge i j 1 ν (z - corner R u)
    set P := potential i j ν (sample R L fun x => collar δ (x - u)) z
    have h15 : |s / g - t| ≤ η' / 2 :=
      (abs_sub_le _ _ _).trans ((add_le_add h9 h10).trans_eq (by ring))
    have h16 : s - P = g * (s / g - t) - (P - g * t) := by
      field_simp
      ring
    rw [h14, h16]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hg]
    have h17 := mul_le_mul_of_nonneg_left h15 hg.le
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity
end
