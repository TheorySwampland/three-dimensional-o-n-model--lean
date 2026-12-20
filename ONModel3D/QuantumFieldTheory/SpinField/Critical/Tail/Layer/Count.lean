module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Seam

/-! The number of omitted block origins and the full comparison
boundary are bounded by the same area-order quantity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

open Pressure

variable {k Q d : ℕ}

def area (k Q : ℕ) : ℝ := 24 * (Q+3:ℝ) * (2^(k+2):ℝ)^2

private theorem box_mono {a b : ℕ} (h : a ≤ b) : box a ⊆ box b := by
  intro x hx
  rw [box_mem_iff] at hx ⊢
  intro i
  have := hx i
  omega

private theorem cube_sub {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    x^3-y^3 ≤ (x-y)*(3*x^2) := by
  rw [show x^3-y^3 = (x-y)*(x^2+x*y+y^2) by ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr h)

theorem shell_le_area (hk : Q+3 ≤ halfSide k) :
    ((box (halfSide k) \ box (halfSide k - (Q+3))).card:ℝ) ≤ area k Q := by
  have hs := box_mono (Nat.sub_le (halfSide k) (Q+3))
  rw [Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs),box_card,box_card,
    area]
  have hh : (2:ℝ)^(k+2) = (halfSide k:ℝ)*2 := by exact_mod_cast double_halfSide k
  have hh' : (Q:ℝ)+3 ≤ (halfSide k:ℝ) := by exact_mod_cast hk
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_sub hk]
  refine (cube_sub (by linarith) (by linarith)).trans ?_
  rw [show (2 * (halfSide k:ℝ)+1) - (2*((halfSide k:ℝ)-(Q+3))+1) = 2*(Q+3) by ring]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(halfSide k:ℝ)+1)
    (by linarith : 2*(halfSide k:ℝ)+1 ≤ 2 * (2:ℝ)^(k+2)) 2
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 3))
    (by positivity)).trans_eq (by ring)

theorem boundary_le_area (hk : Q+3 ≤ halfSide k) :
    ((box (radius k+1) \ box (radius k)).card:ℝ) ≤ area k Q := by
  refine le_trans ?_ (shell_le_area hk)
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset_sdiff
    (box_mono (by unfold radius; omega)) (box_mono (by unfold radius; omega))))

theorem seam_le_area (hQ : 0 < Q) (hk : Q+3 ≤ halfSide k) (h : 2^(k+2) = d*Q) :
    ((Finset.univ \ interior k Q d).card:ℝ) ≤ area k Q := by
  refine le_trans ?_ (shell_le_area hk)
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn (anchor k Q d) ?_ (anchor_injective k d hQ).injOn
  intro p hp
  refine Finset.mem_sdiff.mpr ⟨anchor_mem h p,?_⟩
  exact fun he => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
