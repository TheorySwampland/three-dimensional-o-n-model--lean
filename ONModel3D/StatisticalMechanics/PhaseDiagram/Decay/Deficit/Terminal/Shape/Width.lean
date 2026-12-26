module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Portion

/-! One exceptional slot already forces a large order. Its separation is measured
from the top of the group of possible minima, including at the last order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far

open Finset Filter

variable {s w A a κ d : ℝ} {p : ℤ} {R r n m : ℕ}

theorem base_pos (h : Region s w A R r p) :
    0 ≤ (p:ℝ) + gap A R r / 4 + 2 := by
  obtain ⟨x,_,_,hx⟩ := h.plane
  exact (show (0:ℝ) ≤ x.val 0 by exact_mod_cast (mem_slab.mp x.property).2.1.le).trans hx

theorem base_le (h : Region s w A R r p) :
    (Cap.base A R r p:ℝ) ≤ p + length A R r := by
  have h₁ := Nat.ceil_lt_add_one (base_pos h)
  have hr : (216:ℝ) ≤ r := by exact_mod_cast h.large
  unfold Cap.base
  nlinarith [h.gap_small,h.length_lower]

theorem outer_gap (h : Region s w A R r p) {x : Site}
    (hx : x ∈ outer (slab s w R) A R r p) :
    (Cap.base A R r p:ℝ) + length A R r ≤ x 0 := by
  obtain ⟨hx,hc⟩ := mem_sdiff.mp hx
  have h₁ : (p:ℝ) + 2*length A R r < x 0 :=
    lt_of_not_ge (fun h => hc (mem_filter.mpr ⟨hx,h⟩))
  linarith [base_le h]

theorem height_far (h : Region s w A R r p) {x : Site}
    (hx : x ∈ outer (slab s w R) A R r p) :
    Cap.base A R r p + ⌈length A R r⌉₊ ≤ (x 0).toNat ∧ (x 0).toNat ≤ R := by
  have h₁ := outer_gap h hx
  have h₂ := (mem_slab.mp (mem_filter.mp (mem_sdiff.mp hx).1).1)
  have ht : ((x 0).toNat:ℝ) = x 0 := by exact_mod_cast (Int.toNat_of_nonneg h₂.2.1.le)
  have hb : Cap.base A R r p ≤ (x 0).toNat := by
    exact_mod_cast (show (Cap.base A R r p:ℝ) ≤ (x 0).toNat by linarith [h.length_one])
  have he : length A R r ≤ (((x 0).toNat - Cap.base A R r p:ℕ):ℝ) := by
    rw [Nat.cast_sub hb,ht]
    linarith
  exact ⟨by have := Nat.ceil_le.mpr he; omega,Int.toNat_le.mpr ((h₂.1 0).2)⟩

theorem outer_width (h : Region s w A R r p) {x : Site}
    (hx : x ∈ outer (slab s w R) A R r p) :
    (r:ℝ)^(2-A) ≤ w := by
  have h₁ := outer_gap h hx
  have h₂ := (mem_slab.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).2.2.1
  have hR₀ : (0:ℝ) < R := Nat.cast_pos.mpr ((by norm_num : 1 ≤ 16).trans h.radius)
  refine le_of_mul_le_mul_left ?_ hR₀
  rw [← length,mul_comm _ w]
  linarith [Nat.cast_nonneg (α := ℝ) (Cap.base A R r p)]

theorem first_le (hA : 10 ≤ A) (hκ : κ ≤ a/(A+1))
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hw : (r:ℝ)^(2-A) ≤ (n:ℝ)^(-a)) :
    (firstOrder κ n:ℝ) ≤ 2 * (r:ℝ)^((A-2)/(A+1)) := by
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hn₀ := zero_lt_one.trans_le hn₁
  have hr₀ := zero_lt_one.trans_le hr₁
  have h₀ : (n:ℝ)^a ≤ (r:ℝ)^(A-2) := by
    rw [Real.rpow_neg hn₀.le,show 2-A = -(A-2) by ring,Real.rpow_neg hr₀.le] at hw
    exact (inv_le_inv₀ (by positivity) (by positivity)).mp hw
  have h₁ := Real.rpow_le_rpow (by positivity) h₀ (by positivity : 0 ≤ 1/(A+1))
  rw [← Real.rpow_mul hn₀.le,← Real.rpow_mul hr₀.le,← div_eq_mul_one_div,← div_eq_mul_one_div] at h₁
  have h₂ := (Real.rpow_le_rpow_of_exponent_le hn₁ hκ).trans h₁
  have h₃ : 1 ≤ (r:ℝ)^((A-2)/(A+1)) :=
    Real.one_le_rpow hr₁ (div_nonneg (by linarith) (by linarith))
  unfold firstOrder
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^κ)]


theorem late_first (hA : 10 ≤ A) (hκ : κ ≤ a/(A+1)) (hd : 0 < d) :
    ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, d*r ≤ m →
      (r:ℝ)^(2-A) ≤ (n:ℝ)^(-a) → firstOrder κ n ≤ m := by
  have h₁ : (A-2)/(A+1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  filter_upwards [eventually_ge_atTop 1,Screen.late_power (2/d) h₁]
    with r hr hc n hn m hm hw
  rw [Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ hd,mul_comm _ d] at hc
  exact Nat.cast_le (α := ℝ) |>.mp ((first_le hA hκ hn hr hw).trans (hc.trans hm))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far
end
