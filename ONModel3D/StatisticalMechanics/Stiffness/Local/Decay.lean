module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Measure
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Disintegrate
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Result
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith

/-! Averages over the environment. The hypothesis `Decays` is the stretched
exponential bound for the truncated two-point functions of both colours,
continuity/scalar-variance/field.md (3). It bounds the error of positive signs
outside a finite region, (1), the conditional covariances of distant local
functions, (2), and all moments of the mixed second derivatives of the
logarithm of the density of the angles, (6). Selected states satisfy it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open Mark (Axes)
open Color (amplitude)
open QFTModel.ONModel3D.StatisticalMechanics.Directional (adjacent)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β s C c H : ℝ} {E : Axes N} {e : Spin N}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {A D Λ : Finset Site} {x y : Site}

/-- A stretched exponential of the distance. -/
def profile (c d : ℝ) : ℝ := Real.exp (-(c * d ^ (1/4 : ℝ)))

theorem profile_pos (c d : ℝ) : 0 < profile c d := Real.exp_pos _

theorem profile_anti (hc : 0 ≤ c) {d d' : ℝ} (hd : 0 ≤ d) (h : d ≤ d') :
    profile c d' ≤ profile c d :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hd h (by norm_num)) hc))

/-- A bounded change of the distance costs a constant factor. -/
theorem profile_shift (hc : 0 ≤ c) {d d' r : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (hr : 0 ≤ r)
    (h : d ≤ d' + r) : profile c d' ≤ Real.exp (c * r ^ (1/4 : ℝ)) * profile c d := by
  rw [profile, profile, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := (Real.rpow_le_rpow hd h (by norm_num : (0:ℝ) ≤ 1/4)).trans
    (Real.rpow_add_le_add_rpow hd' hr (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  linarith

/-- The truncated two-point functions of both colours decay in the mean over
the environment. -/
structure Decays (β s : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (C c : ℝ) : Prop where
  nonneg : 0 ≤ C
  rate : 0 < c
  bound : ∀ x y : Site, ∫ σ, pairCovariance β s E σ x y ∂ν.toMeasure ≤ C * profile c (dist x y)

/-- The covariance of two functions of the signs given the environment. -/
def pairCov (β s : ℝ) (E : Axes N) (η : SpinConfiguration N) (f g : Tables → ℝ) : ℝ :=
  ∫ p, f p * g p ∂pairLaw β s E none η -
    (∫ p, f p ∂pairLaw β s E none η) * ∫ p, g p ∂pairLaw β s E none η

theorem integrable_sums (hβ : 0 ≤ β) (s : ℝ) (E : Axes N)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (A D : Finset Site) :
    Integrable (fun σ => ∑ x ∈ A, ∑ y ∈ D, pairCovariance β s E σ x y) ν.toMeasure :=
  integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    integrable_pairCovariance hβ s E ν x y

theorem Decays.sums_le (h : Decays β s E ν C c) (hβ : 0 ≤ β) {r : ℝ} (hr : 0 ≤ r)
    (hAD : ∀ x ∈ A, ∀ y ∈ D, r ≤ dist x y) :
    ∫ σ, ∑ x ∈ A, ∑ y ∈ D, pairCovariance β s E σ x y ∂ν.toMeasure ≤
      A.card * D.card * (C * profile c r) := by
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    integrable_pairCovariance hβ s E ν x y]
  refine (Finset.sum_le_card_nsmul _ _ (D.card * (C * profile c r)) fun x hx => ?_).trans_eq
    (by rw [nsmul_eq_mul, mul_assoc])
  rw [integral_finsetSum _ fun y _ => integrable_pairCovariance hβ s E ν x y]
  refine (Finset.sum_le_card_nsmul _ _ (C * profile c r) fun y hy => ?_).trans_eq
    (by rw [nsmul_eq_mul])
  exact (h.bound x y).trans (mul_le_mul_of_nonneg_left
    (profile_anti h.rate.le hr (hAD x hx y hy)) h.nonneg)

/-- The mean error of positive signs of both colours outside a region. -/
theorem Decays.region_le (h : Decays β s E ν C c) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hA : A ⊆ Λ)
    {f : SpinConfiguration N → Tables → ℝ} {B r : ℝ} (hf : ∀ σ, Reads A (f σ))
    (hB : ∀ σ p, |f σ p| ≤ B) (hr : 0 ≤ r) (hd : ∀ x ∈ A, ∀ z ∈ layer Λ, r ≤ dist x z) :
    ∫ σ, |∫ p, f σ p ∂pairLaw β s E (some Λ) σ - ∫ p, f σ p ∂pairLaw β s E none σ|
      ∂ν.toMeasure ≤ B * (A.card * (layer Λ).card * (C * profile c r)) := by
  have hB0 : 0 ≤ B := by
    obtain ⟨σ⟩ : Nonempty (SpinConfiguration N) := ν.toMeasure.nonempty_of_neZero
    exact (abs_nonneg _).trans (hB σ (fun _ => true, fun _ => true))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable_sums hβ s E ν A (layer Λ)).const_mul B)
    (ae_of_all _ fun σ => abs_pair_region_le hβ hs hA (hf σ) (hB σ))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.sums_le hβ hr hd) hB0

/-- The mean covariance of two distant local functions given the environment. -/
theorem Decays.cov_le (h : Decays β s E ν C c) (hβ : 0 ≤ β)
    {f g : SpinConfiguration N → Tables → ℝ} {B B' r : ℝ} (hf : ∀ σ, Reads A (f σ))
    (hB : ∀ σ p, |f σ p| ≤ B) (hg : ∀ σ, Reads D (g σ)) (hB' : ∀ σ p, |g σ p| ≤ B')
    (hr : 0 ≤ r) (hd : ∀ x ∈ A, ∀ y ∈ D, r ≤ dist x y) :
    ∫ σ, |pairCov β s E σ (f σ) (g σ)| ∂ν.toMeasure ≤
      B * B' * (A.card * D.card * (C * profile c r)) := by
  obtain ⟨σ⟩ : Nonempty (SpinConfiguration N) := ν.toMeasure.nonempty_of_neZero
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hB σ (fun _ => true, fun _ => true))
  have h0' : 0 ≤ B' := (abs_nonneg _).trans (hB' σ (fun _ => true, fun _ => true))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable_sums hβ s E ν A D).const_mul (B * B'))
    (ae_of_all _ fun σ => abs_pair_cov_le hβ (hf σ) (hB σ) (hg σ) (hB' σ))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.sums_le hβ hr hd) (mul_nonneg h0 h0')

/-- Moments of a bounded function from its first moment. -/
theorem integral_rpow_le {F : SpinConfiguration N → ℝ} (hF : Measurable F) {K : ℝ}
    (hK : ∀ σ, |F σ| ≤ K) {p : ℝ} (hp : 1 ≤ p) :
    ∫ σ, |F σ| ^ p ∂ν.toMeasure ≤ K ^ (p - 1) * ∫ σ, |F σ| ∂ν.toMeasure := by
  have hi : Integrable (fun σ => |F σ|) ν.toMeasure :=
    Integrable.of_bound hF.abs.aestronglyMeasurable K (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs, abs_abs]; exact hK σ)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun σ => Real.rpow_nonneg (abs_nonneg _) _)
    (hi.const_mul _) (ae_of_all _ fun σ => ?_)
  have h1 : |F σ| ^ p = |F σ| ^ (p - 1) * |F σ| := by
    rcases (abs_nonneg (F σ)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · conv_rhs => rw [← Real.rpow_one |F σ|]
      rw [← Real.rpow_mul h0.le, one_mul, ← Real.rpow_add h0, sub_add_cancel]
  change |F σ| ^ p ≤ K ^ (p - 1) * |F σ|
  rw [h1]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (hK σ) (by linarith)) (abs_nonneg _)

theorem card_star (x : Site) : (star x).card ≤ 7 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Directional.card_adjacent x))

theorem dist_star {u : Site} (hu : u ∈ star x) : dist x u ≤ 1 := by
  rcases Finset.mem_insert.mp hu with rfl | hu
  · rw [dist_self]
    exact zero_le_one
  · refine (dist_pi_le_iff zero_le_one).mpr fun j => ?_
    obtain ⟨i, rfl | rfl⟩ := Directional.mem_adjacent.mp hu <;> by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
    · subst hj; simp
    · simp [hj]

theorem pairCovariance_le_four (hβ : 0 ≤ β) (E : Axes N) (η : SpinConfiguration N) (x y : Site) :
    pairCovariance β s E η x y ≤ 4 :=
  (add_le_add (Frozen.signCovariance_le hβ (amplitude_nonneg _ _) x y)
    (Frozen.signCovariance_le hβ (amplitude_nonneg _ _) x y)).trans_eq (by norm_num)

theorem abs_curvature_le_const (hβ : 0 ≤ β) (hs : 0 ≤ s) (E : Axes N) (hxy : x ≠ y)
    (η : SpinConfiguration N) : |curvature β s E none x y η| ≤
      2 * β + 2 * (s + 6 * β) * (2 * (s + 6 * β)) * 196 := by
  refine (abs_curvature_le hβ hs E hxy η).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left ?_ (mul_self_nonneg _)))
  · split_ifs
    exacts [le_rfl, by positivity]
  · refine (Finset.sum_le_card_nsmul _ _ 28 fun u _ => ?_).trans ?_
    · refine (Finset.sum_le_card_nsmul _ _ 4 fun w _ => pairCovariance_le_four hβ E η u w).trans ?_
      rw [nsmul_eq_mul]
      have : ((star y).card : ℝ) ≤ 7 := by exact_mod_cast card_star y
      linarith
    · rw [nsmul_eq_mul]
      have : ((star x).card : ℝ) ≤ 7 := by exact_mod_cast card_star x
      linarith

/-- Every moment of the mixed second derivatives of the logarithm of the
density decays like a stretched exponential. -/
theorem Decays.curvature_moment (h : Decays β s E ν C c) (hβ : 0 ≤ β) (hs : 0 ≤ s) {p : ℝ}
    (hp : 1 ≤ p) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Site, x ≠ y →
      ∫ σ, |curvature β s E none x y σ| ^ p ∂ν.toMeasure ≤ K * profile c (dist x y) := by
  let M := 2 * (s + 6 * β) * (2 * (s + 6 * β))
  have hM : 0 ≤ M := mul_self_nonneg _
  let q := Real.exp (c * 2 ^ (1/4 : ℝ))
  have hq : 1 ≤ q := Real.one_le_exp (mul_nonneg h.rate.le (Real.rpow_nonneg zero_le_two _))
  let K₀ := 2 * β + M * 196
  have hK₀ : 0 ≤ K₀ := by positivity
  let K₁ := 2 * β * q + M * (49 * (C * q))
  have hC := h.nonneg
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨K₀ ^ (p - 1) * K₁, mul_nonneg (Real.rpow_nonneg hK₀ _) hK₁, fun x y hxy => ?_⟩
  refine (integral_rpow_le (measurable_curvature hβ s E none x y)
    (fun σ => abs_curvature_le_const hβ hs E hxy σ) hp).trans ?_
  rw [mul_assoc (K₀ ^ (p - 1)) K₁]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK₀ _)
  have hint := integrable_sums hβ s E ν (star x) (star y)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable_const _).add (hint.const_mul M))
    (ae_of_all _ fun σ => abs_curvature_le hβ hs E hxy σ)).trans ?_
  change ∫ σ, ((if y ∈ adjacent x then 2 * β else 0) +
    M * ∑ u ∈ star x, ∑ w ∈ star y, pairCovariance β s E σ u w) ∂ν.toMeasure ≤ _
  rw [integral_add (integrable_const _) (hint.const_mul M), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  have hP := profile_pos c (dist x y)
  have h1 : (if y ∈ adjacent x then 2 * β else 0) ≤ 2 * β * q * profile c (dist x y) := by
    split_ifs with hy
    · have h2 := profile_shift h.rate.le (d := dist x y) (d' := 0) (r := 2) dist_nonneg le_rfl
        zero_le_two ((dist_star (Finset.mem_insert_of_mem hy)).trans (by norm_num))
      rw [profile, Real.zero_rpow (by norm_num), mul_zero, neg_zero, Real.exp_zero] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * β by positivity)
      rw [mul_one, ← mul_assoc] at h3
      exact h3
    · positivity
  have h2 : ∫ σ, ∑ u ∈ star x, ∑ w ∈ star y, pairCovariance β s E σ u w ∂ν.toMeasure ≤
      49 * (C * q) * profile c (dist x y) := by
    rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun w _ =>
      integrable_pairCovariance hβ s E ν u w]
    have hone (u : Site) (hu : u ∈ star x) (w : Site) (hw : w ∈ star y) :
        ∫ σ, pairCovariance β s E σ u w ∂ν.toMeasure ≤ C * (q * profile c (dist x y)) := by
      refine (h.bound u w).trans (mul_le_mul_of_nonneg_left (profile_shift h.rate.le dist_nonneg
        dist_nonneg zero_le_two ?_) hC)
      have h3 := dist_star hu
      have h4 := dist_star hw
      have h5 := dist_triangle4 x u w y
      rw [dist_comm w y] at h5
      linarith
    have hX : 0 ≤ C * (q * profile c (dist x y)) := by positivity
    have hin (u : Site) (hu : u ∈ star x) :
        ∫ σ, ∑ w ∈ star y, pairCovariance β s E σ u w ∂ν.toMeasure ≤
          7 * (C * (q * profile c (dist x y))) := by
      rw [integral_finsetSum _ fun w _ => integrable_pairCovariance hβ s E ν u w]
      refine (Finset.sum_le_card_nsmul _ _ _ (hone u hu)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_star y) hX
    refine (Finset.sum_le_card_nsmul _ _ _ hin).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (show ((star x).card : ℝ) ≤ 7 by exact_mod_cast card_star x) (by positivity)).trans_eq ?_
    ring
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hM)).trans_eq ?_
  simp only [K₁]
  ring

/-- Selected states satisfy the hypothesis, with one rate for all states of the
same temperature, bounded field and mean bounded below along both axes. -/
theorem exists_decays (N : ℕ+) (hβ : 0 < β) {m : ℝ} (hm : 0 < m) (H₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ν : ProbabilityMeasure (SpinConfiguration N)) (e : Spin N) (H s : ℝ)
      (E : Axes N), Frozen.IsSelectedState β e H ν → H ≤ H₀ → m ≤ ⟪E.p, magnetization ν⟫_ℝ →
        m ≤ ⟪E.q, magnetization ν⟫_ℝ → H * ⟪e.val, E.p⟫_ℝ = s → H * ⟪e.val, E.q⟫_ℝ = s →
          Decays β s E ν 18 c := by
  obtain ⟨c, hc, h⟩ := Frozen.exists_covariance_decay N hβ hm H₀
  refine ⟨c, hc, fun ν e H s E hν hH hp hq hsp hsq => ⟨by norm_num, hc, fun x y => ?_⟩⟩
  have h1 : ∫ σ, Frozen.signCovariance β s (amplitude E.p σ) x y ∂ν.toMeasure ≤
      9 * profile c (dist x y) := by
    have h2 := h ν e (axisP E) H hν hH hp x y
    have h3 : H * ⟪e.val, (axisP E).val⟫_ℝ = s := hsp
    simp only [Frozen.frozenCovariance, h3] at h2
    exact h2
  have h2 : ∫ σ, Frozen.signCovariance β s (amplitude E.q σ) x y ∂ν.toMeasure ≤
      9 * profile c (dist x y) := by
    have h2 := h ν e (axisQ E) H hν hH hq x y
    have h3 : H * ⟪e.val, (axisQ E).val⟫_ℝ = s := hsq
    simp only [Frozen.frozenCovariance, h3] at h2
    exact h2
  have hi (u : SpinSpace N) : Integrable (fun σ => Frozen.signCovariance β s (amplitude u σ) x y)
      ν.toMeasure := by
    refine Integrable.of_bound (measurable_signCovariance hβ.le s u x y).aestronglyMeasurable 2
      (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (Frozen.signCovariance_nonneg hβ.le (amplitude_nonneg u σ) x y)]
    exact Frozen.signCovariance_le hβ.le (amplitude_nonneg u σ) x y
  simp only [pairCovariance]
  rw [integral_add (hi E.p) (hi E.q)]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
