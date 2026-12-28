module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Branch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! A single Möbius transformation puts the four points back into
radial order after exchanging the first and third positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Mobius

open Filter Complex Branch
open scoped Topology

def frame (ξ : ℂ) : Fin 4 → ℂ := ![-ξ, ξ, 1, -1]

def swap : Equiv.Perm (Fin 4) := Equiv.swap 0 2

def target (x : ℂ) : ℂ := (1 - x) / (1 + x)

/-- Translation, inversion, a complex similarity and a final translation. -/
def move (x w : ℂ) : ℂ := -(target x) + 2 * x * target x / (w + x)

def Interior (ξ : ℂ) : Prop := ξ ≠ 0 ∧ ‖ξ‖ < 1

theorem Interior.ne_one {ξ : ℂ} (h : Interior ξ) : ξ ≠ 1 := by
  intro he
  exact h.2.ne (by rw [he, norm_one])

theorem Interior.ne_neg_one {ξ : ℂ} (h : Interior ξ) : ξ ≠ -1 := by
  intro he
  exact h.2.ne (by rw [he, norm_neg, norm_one])

theorem Interior.square {x : ℂ} (h : Interior x) : Interior (x ^ 2) :=
  ⟨pow_ne_zero _ h.1, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h.2 (by decide)⟩

theorem Interior.plus {x : ℂ} (h : Interior x) : 1 + x ≠ 0 := by
  rw [add_comm, Ne, eq_neg_iff_add_eq_zero.symm]
  exact h.ne_neg_one

theorem Interior.target_ne {x : ℂ} (h : Interior x) : target x ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (Ne.symm h.ne_one)) h.plus

theorem Interior.target_inside {x : ℂ} (h : Interior x) (hp : 0 < x.re) :
    Interior (target x) := by
  refine ⟨h.target_ne, ?_⟩
  rw [target, norm_div, div_lt_one (norm_pos_iff.mpr h.plus)]
  have h₀ := norm_nonneg (1 - x)
  have h₁ := norm_nonneg (1 + x)
  have hs : ‖1 - x‖ ^ 2 < ‖1 + x‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im]
    nlinarith
  exact (sq_lt_sq₀ h₀ h₁).mp hs

theorem Interior.frame_injective {ξ : ℂ} (h : Interior ξ) : Function.Injective (frame ξ) := by
  have h₁ : -ξ ≠ ξ := fun he => h.1 (neg_eq_self.mp he)
  have h₂ : -ξ ≠ 1 := fun he => h.ne_neg_one (neg_eq_iff_eq_neg.mp he)
  have h₃ : -ξ ≠ -1 := fun he => h.ne_one (neg_injective he)
  have h₄ : (1 : ℂ) ≠ -1 := by norm_num
  simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, Fin.forall_fin_succ]
  simp [frame, h₁, h₂, h₃, h₄, h.ne_one, h.ne_neg_one, h₁.symm, h₂.symm, h₃.symm, h₄.symm,
    h.ne_one.symm, h.ne_neg_one.symm]

theorem Interior.poles {x : ℂ} (h : Interior x) :
    ∀ i, frame (x ^ 2) i + x ≠ 0 := by
  have hp : x + 1 ≠ 0 := by rw [add_comm]; exact h.plus
  have hm : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h.ne_one)
  intro i
  fin_cases i
  · change -(x ^ 2) + x ≠ 0
    rw [show -(x ^ 2) + x = x * (1 - x) by ring]
    exact mul_ne_zero h.1 hm
  · change x ^ 2 + x ≠ 0
    rw [show x ^ 2 + x = x * (x + 1) by ring]
    exact mul_ne_zero h.1 hp
  · exact h.plus
  · change -1 + x ≠ 0
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr h.ne_one

theorem Interior.frame_move {x : ℂ} (h : Interior x) :
    (fun i => move x (frame (x ^ 2) (swap i))) = frame (target x ^ 2) := by
  have hp := h.plus
  have hm := sub_ne_zero.mpr (Ne.symm h.ne_one)
  have hx := h.1
  have h₃ : -1 + x ≠ 0 := h.poles 3
  funext i
  fin_cases i
  · change move x 1 = -(target x ^ 2)
    unfold move target
    field_simp
    ring
  · change move x (x ^ 2) = target x ^ 2
    rw [move, show x ^ 2 + x = x * (1 + x) by ring, target]
    field_simp
    ring
  · change move x (-(x ^ 2)) = 1
    rw [move, show -(x ^ 2) + x = x * (1 - x) by ring, target]
    field_simp
    ring
  · change move x (-1) = -1
    unfold move target
    field_simp
    ring

private def odds (ξ : ℂ) : ℂ := 4 * ξ / (1 - ξ) ^ 2

private theorem reciprocal {x : ℂ} (h : Interior x) :
    odds (target x ^ 2) = (odds (x ^ 2))⁻¹ := by
  have hp := h.plus
  have hx := h.1
  have hd : 1 - target x ^ 2 = 4 * x / (1 + x) ^ 2 := by
    unfold target
    field_simp
    ring
  rw [odds, hd, target, odds, inv_div]
  field_simp
  ring

private theorem unique {x y : ℂ} (hx : Interior x) (hy : Interior y)
    (he : odds x = odds y) : x = y := by
  have hm : 1 - x * y ≠ 0 := sub_ne_zero.mpr (fun h => by
    have ht : ‖x * y‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg x) hy.2.le).trans_lt hx.2
    exact ht.ne (by rw [← h, norm_one]))
  have hp := (div_eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hx.ne_one)))
    (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hy.ne_one)))).mp he
  have : (x - y) * (1 - x * y) = 0 := by linear_combination hp / 4
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hm)

theorem near : ∀ᶠ z in 𝓝 (0 : ℂ),
    Regular z ∧ Interior (rho z) ∧ 0 < (rho z).re := by
  have hc := regular_zero.rho_diff.continuousAt
  have he : rho 0 = ↑(radius 0) := by simpa only [ofReal_zero] using rho_real 0
  have h₀ : ‖rho 0‖ < 1 := by
    rw [he, norm_real, Real.norm_eq_abs, abs_of_pos (radius_mem 0).1]
    exact (radius_mem 0).2
  have h₁ : 0 < (rho 0).re := by rw [he, ofReal_re]; exact (radius_mem 0).1
  filter_upwards [regular_near, hc.norm.eventually (gt_mem_nhds h₀),
    (continuous_re.continuousAt.comp hc).eventually (lt_mem_nhds h₁)] with z hz hn hp
  exact ⟨hz, ⟨slitPlane_ne_zero hz.target, hn⟩, hp⟩

/-- The point at opposite logarithmic odds is the image under the
explicit exchange map. Uniqueness only uses the open unit disk. -/
theorem exchange : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ x : ℂ, Interior x ∧
    rho z = x ^ 2 ∧ rho (-z) = target x ^ 2 := by
  have ht : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : ℂ)
  filter_upwards [near, ht.eventually near] with z hz hn
  let x := sqrt (rho z)
  have hx : x ^ 2 = rho z := by
    rw [show x = sqrt (rho z) from rfl, sqrt_eq_exp hz.2.1.1, sq, ← exp_add, add_halves,
      exp_log hz.2.1.1]
  have hp : 0 < x.re := by
    have h₀ := hz.2.2
    unfold x
    rw [sqrt_eq_real_add_ite]
    split <;> simp only [add_re, ofReal_re, mul_I_re, mul_im, ofReal_im, one_re,
      one_im, neg_re, neg_im, mul_zero, zero_mul, add_zero, neg_zero] <;> positivity
  have hi : Interior x := by
    refine ⟨fun he => hp.ne' (by rw [he, zero_re]), ?_⟩
    have h₂ := hz.2.1.2
    rw [← hx, norm_pow] at h₂
    nlinarith
  refine ⟨x, hi, hx.symm, unique hn.2.1 (hi.target_inside hp).square ?_⟩
  rw [reciprocal hi, hx, odds, odds, hz.1.odds, hn.1.odds, mul_neg, exp_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Mobius
