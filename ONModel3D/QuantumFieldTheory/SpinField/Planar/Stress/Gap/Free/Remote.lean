module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Regular
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Moving a translated magnetic word to a fixed annulus

Every leg remains strictly outside the ball of exceptional points
throughout the dilation. A derivative identity therefore suffices to
transfer the estimate at the compressed configuration to infinity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace


def moved {m : ℕ} (z : Fin m → Space) (t : Space) (s : ℝ) (i : Fin m) : Space :=
  s • (z i + t)

/-- The annular estimate has one factor of the inverse magnetic
normalization per letter. Only one separated cluster is tested. -/
structure Remote (δ : ℝ) (f : Space → ℝ) (q : ℝ) where
  m : ℕ
  z : Fin m → Space
  injective : Function.Injective z
  R : ℝ
  radius : 0 ≤ R
  word : (Fin m → Space) → ℝ
  initial : ∀ t, (∀ i, R < ‖z i+t‖) → f t = word (fun i => z i+t)
  dilation : ∀ t s, 0 < s → (∀ i, R < ‖moved z t s i‖) →
    HasDerivAt (fun r => (r^δ)^m * word (moved z t r)) 0 s
  annulus : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∀ y : Fin m → Space, (∀ i, R+1 ≤ ‖y i‖ ∧ ‖y i‖ ≤ R+3) →
    (∀ i j, i ≠ j → c*s ≤ dist (y i) (y j)) → |word y| ≤ C * (s^(-δ))^m
  cluster : ∃ w : Space, R < ‖w‖ ∧ ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
    |(s^δ)^m * word (fun i => w + s • z i) - q| ≤ C * Real.sqrt s

theorem separation {m : ℕ} {z : Fin m → Space} (hz : Function.Injective z) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, i ≠ j → c ≤ dist (z i) (z j) := by
  let S := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp,hl⟩ := S.exists_min_image (fun p => dist (z p.1) (z p.2)) hs
    exact ⟨_,dist_pos.mpr (hz.ne (Finset.mem_filter.mp hp).2),fun i j hij =>
      hl (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)⟩
  exact ⟨1,one_pos,fun i j hij =>
    (hs ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩).elim⟩

namespace Remote

variable {δ q s : ℝ} {f : Space → ℝ} (h : Remote δ f q)

theorem transfer (t : Space) (hs : 0 < s) (hu : s ≤ 1)
    (hz : ∀ i, h.R < ‖moved h.z t s i‖) :
    f t = (s^δ)^h.m * h.word (moved h.z t s) := by
  have he (r : ℝ) (hr : s ≤ r) (i : Fin h.m) : h.R < ‖moved h.z t r i‖ := by
    refine (hz i).trans_le ?_
    simp only [moved,norm_smul,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos (hs.trans_le hr)]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  let u (r : ℝ) := (r^δ)^h.m * h.word (moved h.z t r)
  have hd (r : ℝ) (hr : s ≤ r) : HasDerivAt u 0 r :=
    h.dilation t r (hs.trans_le hr) (he r hr)
  have h₁ : f t = u 1 := by
    rw [h.initial t (fun i => by simpa [moved] using he 1 hu i)]
    have hm : moved h.z t 1 = fun i => h.z i + t := funext fun _ => one_smul _ _
    simp [u,hm]
  rcases hu.eq_or_lt with h'|h'
  · subst s
    exact h₁
  obtain ⟨_,_,h₂⟩ := exists_hasDerivAt_eq_slope u (fun _ => 0) h'
    (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt) (fun r hr => hd r hr.1.le)
  exact h₁.trans (sub_eq_zero.mp (by simpa using (div_eq_iff (sub_pos.mpr h').ne').mp h₂.symm))

theorem normalized_bound (s : ℝ) (hs : 0 < s) (hu : s ≤ 1)
    {C : ℝ} (t : Space) (ht : ∀ i, h.R < ‖moved h.z t s i‖)
    (hc : |h.word (moved h.z t s)| ≤ C * (s^(-δ))^h.m) :
    |f t| ≤ C := by
  rw [h.transfer t hs hu ht,abs_mul,abs_of_pos (pow_pos (Real.rpow_pos_of_pos hs _) _)]
  refine (mul_le_mul_of_nonneg_left hc (pow_pos (Real.rpow_pos_of_pos hs _) _).le).trans_eq ?_
  rw [Real.rpow_neg hs.le,inv_pow,mul_left_comm,
    mul_inv_cancel₀ (pow_pos (Real.rpow_pos_of_pos hs _) _).ne',mul_one]

end Remote

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
