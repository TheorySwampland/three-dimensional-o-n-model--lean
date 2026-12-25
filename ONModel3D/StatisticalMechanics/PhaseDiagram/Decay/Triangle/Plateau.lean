module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius

/-! The plateau is between zero and one, it is one well inside the shelf and vanishes
outside a neighbourhood of the shelf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open Duration (Window)
open Fourth (cube cube_apply)
open Radial (rad mem_box_iff rad_le_iff)

variable {l r : ℕ} {x c : Site}

theorem tile_apply (r : ℕ) (c x : Site) : tile r c x = if x - c ∈ box r then 1 else 0 := by
  have h := Finsupp.mapDomain_apply_of_injective (add_left_injective c) (cube r) (x - c)
  simp only [sub_add_cancel] at h
  rw [tile, h, cube_apply]

theorem plateau_apply (l : ℕ) (x : Site) :
    plateau l x = ((shelf l).filter fun c => x - c ∈ box (2 ^ (l - 8))).card /
      (box (2 ^ (l - 8))).card := by
  rw [plateau, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, Pressure.box_card]
  simp only [tile_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  push_cast
  rw [div_eq_inv_mul]

theorem plateau_nonneg (l : ℕ) : 0 ≤ plateau l := fun x => by
  rw [plateau_apply]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem box_pos (r : ℕ) : 0 < (box r).card := by
  rw [Pressure.box_card]
  positivity

theorem plateau_le_one (l : ℕ) (x : Site) : plateau l x ≤ 1 := by
  rw [plateau_apply]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card_of_injOn (fun c => x - c)
    (fun c hc => (Finset.mem_filter.mp hc).2) (sub_right_injective.injOn)

theorem rad_sub_le (x y : Site) : rad (x - y) ≤ rad x + rad y := by
  rw [rad_le_iff]
  intro k
  have h1 := Radial.natAbs_le_rad x k
  have h2 := Radial.natAbs_le_rad y k
  rw [Pi.sub_apply]
  omega

theorem plateau_eq_one (h0 : x 0 + 2 ^ (l - 8) ≤ 2 ^ (l - 6))
    (hr : rad x + 2 ^ (l - 8) ≤ 2 ^ (l + 3)) : plateau l x = 1 := by
  rw [plateau_apply]
  have hc : (shelf l).filter (fun c => x - c ∈ box (2 ^ (l - 8))) =
      (box (2 ^ (l - 8))).image fun y => x - y := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_image, shelf]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨x - c, h, sub_sub_cancel _ _⟩
    · rintro ⟨y, hy, rfl⟩
      have h1 := mem_box_iff.mp hy
      refine ⟨⟨mem_box_iff.mpr ((rad_sub_le x y).trans (by omega)), ?_⟩, by rwa [sub_sub_cancel]⟩
      have h2 := (Radial.natAbs_le_rad y 0).trans h1
      have h3 : -(y 0) ≤ ((2 ^ (l - 8) : ℕ) : ℤ) := by omega
      push_cast at h3
      rw [Pi.sub_apply]
      omega
  rw [hc, Finset.card_image_of_injective _ sub_right_injective]
  exact div_self (by exact_mod_cast (box_pos _).ne')

theorem plateau_support (hx : x ∈ (plateau l).support) :
    x 0 ≤ 2 ^ (l - 6) + 2 ^ (l - 8) ∧ rad x ≤ 2 ^ (l + 3) + 2 ^ (l - 8) := by
  rw [Finsupp.mem_support_iff, plateau_apply] at hx
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h => hx (by rw [h]; simp))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hc
  obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
  have h5 := mem_box_iff.mp h2
  have h6 := mem_box_iff.mp h3
  constructor
  · have h7 := (Radial.natAbs_le_rad (x - c) 0).trans h5
    rw [Pi.sub_apply] at h7
    have h8 : x 0 - c 0 ≤ ((2 ^ (l - 8) : ℕ) : ℤ) := by omega
    push_cast at h8
    linarith
  · have h7 := rad_sub_le (x - c) (-c)
    rw [sub_neg_eq_add, sub_add_cancel, Radial.rad_neg] at h7
    omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
