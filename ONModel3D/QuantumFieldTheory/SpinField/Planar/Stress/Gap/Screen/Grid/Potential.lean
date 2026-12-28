module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Label

/-! # A nonnegative cutoff with constant values at the two field ends -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

def potential (R L r : ℕ) (S : Finset Site) (x : Site) :=
  1 + ∑ j ∈ nodes R r, (label R L r S j - 1) * tent r x j

theorem sum_restrict {A B : Finset Site} {f : Site → ℝ}
    (ha : ∀ j, f j ≠ 0 → j ∈ A) (hb : ∀ j, f j ≠ 0 → j ∈ B) :
    (∑ j ∈ A, f j) = ∑ j ∈ B, f j := by
  calc
    _ = ∑ j ∈ A ∪ B, f j :=
      Finset.sum_subset Finset.subset_union_left (fun j _ hn => by
        by_contra h
        exact hn (ha _ h))
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun j _ hn => by
      by_contra h
      exact hn (hb _ h))).symm

theorem potential_eq (h : Scale r L R) (S : Finset Site) (x : Site) :
    potential R L r S x = ∑ j ∈ corners r x, label R L r S j * tent r x j := by
  rw [potential]
  have he : (∑ j ∈ nodes R r, (label R L r S j - 1) * tent r x j) =
      ∑ j ∈ corners r x, (label R L r S j - 1) * tent r x j := by
    refine sum_restrict (fun j hj => ?_) (fun _ hj => corner_mem h.pos (mul_ne_zero_iff.mp hj).2)
    by_contra hn
    exact hj (by rw [label_out h S hn, sub_self, zero_mul])
  rw [he]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, corners_sum h.pos]
  ring

theorem potential_nonneg (h : Scale r L R) (S : Finset Site) : 0 ≤ potential R L r S := by
  intro x
  rw [potential_eq h]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (level_bound R _).1 (tent_nonneg h.pos x j)

theorem potential_const (h : Scale r L R) {c : ℝ}
    (he : ∀ j, dist x (center r j) ≤ ↑(2*r:ℕ) → label R L r S j = c) :
    potential R L r S x = c := by
  rw [potential_eq h]
  have hh (j) : label R L r S j * tent r x j = c * tent r x j := by
    by_cases hj : tent r x j = 0
    · simp [hj]
    rw [he j (tent_local h.pos hj)]
  simp only [hh, ← Finset.mul_sum, corners_sum h.pos, mul_one]

theorem potential_inner (h : Scale r L R) (S : Finset Site) :
    ∀ x ∈ Pressure.inner R, potential R L r S x = 0 := by
  intro x hx
  refine potential_const h fun j hj => ?_
  have h₁ := mem_box_norm.mp (Finset.mem_inter.mp hx).1
  rw [Nat.cast_mul, Nat.cast_ofNat, dist_eq_norm] at hj
  have h₂ := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hj)).1
  exact mark_near (by linarith [h.le, h.real, Nat.cast_nonneg (α := ℝ) L])

theorem potential_seam (h : Scale r L R) (S : Finset Site) :
    ∀ x ∈ Pressure.seam R, potential R L r S x = 1 := by
  intro x hx
  refine potential_const h fun j hj => ?_
  have h₁ := Thin.wall_norm hx
  rw [Nat.cast_mul, Nat.cast_ofNat] at h₁
  rw [Nat.cast_mul, Nat.cast_ofNat, dist_eq_norm] at hj
  have h₂ := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hj)).2
  exact mark_out h.radius (by linarith [h.le, h.real, Nat.cast_nonneg (α := ℝ) L])

open Screen.Flow (p b coeff)

variable {a : Fin 3}

theorem transverse_shift (r : ℕ) (a : Fin 3) (x j : Site) :
    (∏ i ∈ Finset.univ.erase a, b r ((x+step a) i - (r:ℤ) * j i)) =
      ∏ i ∈ Finset.univ.erase a, b r ((x - center r j) i) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Pi.add_apply, step, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1, add_zero,
    Pi.sub_apply, center_apply]

theorem transverse_node (r : ℕ) (a : Fin 3) (x j : Site) :
    (∏ i ∈ Finset.univ.erase a, b r ((x - center r (j+step a)) i)) =
      ∏ i ∈ Finset.univ.erase a, b r ((x - center r j) i) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Pi.sub_apply, center_apply, Pi.add_apply, step,
    Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1, add_zero, Pi.sub_apply, center_apply]

theorem tent_split (r : ℕ) (a : Fin 3) (x j : Site) :
    tent r x j =
      b r (x a - (r:ℤ) * j a) * ∏ i ∈ Finset.univ.erase a, b r (x i - (r:ℤ)*j i) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ a)).symm

theorem tent_diff (r : ℕ) (a : Fin 3) (x j : Site) :
    tent r (x + step a) j - tent r x j =
      coeff r a (x - center r j) - coeff r a (x - center r (j + step a)) := by
  rw [tent_split r a, tent_split r a, transverse_shift, coeff, coeff, transverse_node]
  simp only [Pi.add_apply, Pi.sub_apply, center_apply, step, Pi.single_eq_same, b]
  rw [show x a + 1 - (r:ℤ) * j a = x a - (r:ℤ) * j a + 1 by ring,
    show x a - (r:ℤ) * (j a + 1) = x a - (r:ℤ) * j a - r by ring,
    show x a - (r:ℤ) * j a + 1 - r = x a - (r:ℤ) * j a - r + 1 by ring]
  ring

theorem shifted_sum (h : Scale r L R) (S : Finset Site) (a : Fin 3) (f : Site → ℝ) :
    (∑ j ∈ nodes R r, (label R L r S j - 1) * f (j + step a)) =
      ∑ j ∈ nodes R r, (label R L r S (j - step a) - 1) * f j := by
  let g (j : Site) := (label R L r S (j - step a) - 1) * f j
  let e := (Equiv.addRight (step a)).toEmbedding
  have hm : ∀ j, g j ≠ 0 → j - step a ∈ nodes R r := by
    intro j hj
    by_contra hn
    exact hj (by unfold g; rw [label_out h S hn, sub_self, zero_mul])
  have hh : ∀ j, g j ≠ 0 → j ∈ nodes R r := by
    intro j hj
    by_contra hn
    have hd' : delta R L r S a j = 0 := by
      by_contra he
      exact hn (delta_node h he)
    have h₁ : label R L r S j = label R L r S (j - step a) := sub_eq_zero.mp hd'
    exact hj (by unfold g; rw [← h₁, label_out h S hn, sub_self, zero_mul])
  refine Eq.trans ?_ (sum_restrict (A := (nodes R r).map e) (f := g) ?_ hh)
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => by simp [g, e]
  intro j hj
  exact Finset.mem_map.mpr ⟨_, hm _ hj, sub_add_cancel _ _⟩

theorem potential_diff (h : Scale r L R) (S : Finset Site) (a : Fin 3) (x : Site) :
    potential R L r S (x + step a) - potential R L r S x =
      ∑ j ∈ nodes R r, delta R L r S a j * coeff r a (x - center r j) := by
  simp only [potential, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub,
    tent_diff]
  have he := shifted_sum h S a (fun j => coeff r a (x - center r j))
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [he, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold delta; ring

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
