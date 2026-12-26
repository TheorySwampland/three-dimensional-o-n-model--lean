module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Rotation
import Mathlib.Tactic

/-! Conditional fourth moments of two distinct coordinates, with a test
depending on a third coordinate. The dimension factor cancels on normalization. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory PhaseDiagram
open Moderate.Site (sphere_integrable integral_share continuous_spin spin_sq_le sum_sq)

variable {N : ℕ+} {a b c : Fin N} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
  {ψ : ℝ → ℝ} (hψ : Continuous ψ)

def pair (a b : Fin N) (t : Spin N) : ℝ := t.val a ^ 2 * t.val b ^ 2

theorem pair_nonneg (a b : Fin N) (t : Spin N) : 0 ≤ pair a b t :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem continuous_pair (a b : Fin N) : Continuous (pair a b) :=
  ((continuous_spin a).pow 2).mul ((continuous_spin b).pow 2)

include hab hca hcb in
theorem fourth (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    ∫ t, t.val a ^ 4 * ψ (t.val c) ∂sphereLaw N =
      3 * ∫ t, pair a b t * ψ (t.val c) ∂sphereLaw N := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b)
  have hu (t : Spin N) : (rotateSpin U t).val b = t.val a := by
    change t.val (Equiv.swap a b b) = _
    rw [Equiv.swap_apply_right]
  have hv (t : Spin N) : (rotateSpin U t).val c = t.val c := by
    change t.val (Equiv.swap a b c) = _
    rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
  have hs : ∫ t, t.val b ^ 4 * ψ (t.val c) ∂sphereLaw N =
      ∫ t, t.val a ^ 4 * ψ (t.val c) ∂sphereLaw N := by
    rw [← (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding]
    simp only [hu, hv]
  have hq : ∫ t, (t.val a ^ 2 - t.val b ^ 2) ^ 2 * ψ (t.val c) ∂sphereLaw N =
      4 * ∫ t, pair a b t * ψ (t.val c) ∂sphereLaw N := by
    rw [← (rotateSpin_measurePreserving (Five.Harmonic.eighth hab)).integral_comp
      (turn hab).measurableEmbedding, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change ((turn hab t).val a ^ 2 - (turn hab t).val b ^ 2) ^ 2 * ψ ((turn hab t).val c) = 4 * (pair a b t * ψ (t.val c))
    rw [turn_second, turn_other hab hca hcb, pair]
    ring
  have hi (k : Fin N) : Integrable (fun t : Spin N => t.val k ^ 4 * ψ (t.val c)) (sphereLaw N) :=
    sphere_integrable (((Moderate.Site.continuous_spin k).pow 4).mul (hψ.comp (continuous_spin c)))
  have hj : Integrable (fun t => pair a b t * ψ (t.val c)) (sphereLaw N) :=
    sphere_integrable ((continuous_pair a b).mul (hψ.comp (continuous_spin c)))
  have he : ∫ t, (t.val a ^ 2 - t.val b ^ 2) ^ 2 * ψ (t.val c) ∂sphereLaw N =
      ((∫ t, t.val a ^ 4 * ψ (t.val c) ∂sphereLaw N) +
        ∫ t, t.val b ^ 4 * ψ (t.val c) ∂sphereLaw N) -
      2 * ∫ t, pair a b t * ψ (t.val c) ∂sphereLaw N := by
    rw [← integral_add (hi a) (hi b), ← integral_const_mul]
    refine Eq.trans ?_ (integral_sub ((hi a).add (hi b)) (hj.const_mul 2))
    exact integral_congr_ae (ae_of_all _ fun t => by simp only [pair]; ring)
  rw [hs] at he
  linarith only [hq, he]

include hab hca hcb hψ in
theorem integral_pair :
    ∫ t, (1 - t.val c ^ 2) ^ 2 * ψ (t.val c) ∂sphereLaw N =
      (((N : ℕ) : ℝ) - 1) * (((N : ℕ) : ℝ) + 1) *
        ∫ t, pair a b t * ψ (t.val c) ∂sphereLaw N := by
  let M := ∫ t, pair a b t * ψ (t.val c) ∂sphereLaw N
  have hv (k : Fin N) (hk : k ∈ Finset.univ.erase c) :
      ∫ t, pair a k t * ψ (t.val c) ∂sphereLaw N =
        M + if a = k then 2 * M else 0 := by
    by_cases ha : a = k
    · subst k
      rw [ite_eq_left rfl, show pair a a = fun t => t.val a ^ 4 by funext t; unfold pair; ring]
      rw [fourth hab hca hcb ψ hψ]
      change 3 * M = _
      ring
    rw [ite_eq_right ha, add_zero]
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap b k)
    have hu (t : Spin N) : (rotateSpin U t).val k = t.val b := by
      change t.val (Equiv.swap b k k) = _
      rw [Equiv.swap_apply_right]
    have ha' (t : Spin N) : (rotateSpin U t).val a = t.val a := by
      change t.val (Equiv.swap b k a) = _
      rw [Equiv.swap_apply_of_ne_of_ne hab ha]
    have hc' (t : Spin N) : (rotateSpin U t).val c = t.val c := by
      change t.val (Equiv.swap b k c) = _
      rw [Equiv.swap_apply_of_ne_of_ne hcb (Finset.ne_of_mem_erase hk).symm]
    rw [← (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding]
    simp only [pair, hu, ha', hc', M]
  have he (t : Spin N) : t.val a ^ 2 * ((1 - t.val c ^ 2) * ψ (t.val c)) =
      ∑ k ∈ Finset.univ.erase c, pair a k t * ψ (t.val c) := by
    have h := sum_sq t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
    simp only [pair, ← Finset.sum_mul, ← Finset.mul_sum, eq_sub_of_add_eq' h, mul_assoc]
  let φ := fun y => (1 - y ^ 2) * ψ y
  have hc : Continuous φ := (continuous_const.sub (continuous_id.pow 2)).mul hψ
  have hi (k : Fin N) : Integrable (fun t => pair a k t * ψ (t.val c)) (sphereLaw N) :=
    sphere_integrable ((continuous_pair a k).mul (hψ.comp (continuous_spin c)))
  have h := integral_share hca.symm hc
  have hmem : a ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hca.symm, Finset.mem_univ _⟩
  simp only [φ, he] at h
  rw [integral_finsetSum _ fun k _ => hi k, Finset.sum_congr rfl hv,
    Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq, ite_eq_left hmem,
    Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub N.pos, Nat.cast_one] at h
  simp only [sq, mul_assoc] at h ⊢
  rw [h]
  unfold M
  ring

include hab hca hcb hψ in
theorem pair_lower (h0 : ∀ y, 0 ≤ ψ y) :
    (∫ t, pair a b t ∂sphereLaw N) *
      (∫ t, (1 - t.val c ^ 2) ^ 4 * ψ (t.val c) ∂sphereLaw N) ≤
        ∫ t, pair a b t * ψ (t.val c) ∂sphereLaw N := by
  have hr (n : ℕ) : Continuous fun t : Spin N => (1 - t.val c ^ 2) ^ n :=
    (continuous_const.sub ((continuous_spin c).pow 2)).pow n
  have hi (n : ℕ) : Integrable (fun t : Spin N => (1 - t.val c ^ 2) ^ n * ψ (t.val c))
      (sphereLaw N) := sphere_integrable ((hr n).mul (hψ.comp (continuous_spin c)))
  have he := integral_pair hab hca hcb (ψ := fun _ => 1) continuous_const
  simp only [mul_one] at he
  have h1 := integral_mono (sphere_integrable (hr 2)) (integrable_const (1 : ℝ)) fun t =>
    pow_le_one₀ (sub_nonneg.mpr (spin_sq_le t c)) (sub_le_self _ (sq_nonneg _))
  rw [integral_const, probReal_univ, one_smul, he] at h1
  have h2 := integral_mono (hi 4) (hi 2) fun t =>
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (sub_nonneg.mpr (spin_sq_le t c))
      (sub_le_self _ (sq_nonneg _)) (by decide : 2 ≤ 4)) (h0 _)
  rw [integral_pair hab hca hcb hψ] at h2
  refine (mul_le_mul_of_nonneg_left h2 (integral_nonneg (pair_nonneg a b))).trans ?_
  rw [← mul_assoc, mul_comm (∫ t, pair a b t ∂sphereLaw N)]
  exact mul_le_of_le_one_left (integral_nonneg fun t =>
    mul_nonneg (pair_nonneg a b t) (h0 _)) h1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
