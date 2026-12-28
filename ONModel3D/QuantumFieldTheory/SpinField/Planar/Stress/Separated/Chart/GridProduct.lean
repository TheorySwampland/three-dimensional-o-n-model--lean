module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Grid

/-!
# Interpolation in a physical grid box

Each coordinate is sampled on the centered progression. A holomorphic
disk along each coordinate line through the grid yields an exponential
error estimate on the grid, with no prior extension off it.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Finset Function


variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Norm cost per degree for the tensor product operator. -/
def dimensionCost (ι : Type) [Fintype ι] : ℝ := cost ^ Fintype.card ι

theorem one_le_dimensionCost (ι : Type) [Fintype ι] : 1 ≤ dimensionCost ι :=
  one_le_pow₀ one_le_cost

theorem dimensionCost_pos (ι : Type) [Fintype ι] : 0 < dimensionCost ι :=
  zero_lt_one.trans_le (one_le_dimensionCost ι)

/-- Full tensor product using physical lattice nodes in each coordinate. -/
def regular (a : Spacing) (s : ℝ) (m : ℕ) (F : (ι → ℂ) → ℂ) : (ι → ℂ) → ℂ :=
  product m 0 (fun _ => stride a s m) univ.toList F

/-- One holomorphic disk through each coordinate line of this lattice box. -/
def Sections (a : Spacing) (s R M : ℝ) (F : (ι → ℂ) → ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, z i ∈ Grid a s) → ∀ i, ∃ H : ℂ → ℂ,
    DifferentiableOn ℂ H (ball 0 (2 * R)) ∧ (∀ w ∈ ball 0 (2 * R), ‖H w‖ ≤ M) ∧
    ∀ w ∈ Grid a s, H w = F (update z i w)

variable {a : Spacing} {s R M q : ℝ} {m : ℕ} {F G : (ι → ℂ) → ℂ} {z : ι → ℂ}

theorem regular_differentiable (a : Spacing) (s : ℝ) (m : ℕ) (F : (ι → ℂ) → ℂ) :
    Differentiable ℂ (regular a s m F) := differentiable_product _ _ _ _

theorem regular_sub (a : Spacing) (s : ℝ) (m : ℕ) (F G : (ι → ℂ) → ℂ) (z : ι → ℂ) :
    regular a s m F z - regular a s m G z = regular a s m (fun y => F y - G y) z :=
  product_sub _ _ _ _ _ _ _

theorem regular_reproduce (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s)
    {l : ℕ} (hl : 0 < l) (hlm : l ≤ m) (F : (ι → ℂ) → ℂ) (z : ι → ℂ) :
    regular a s m (regular a s l F) z = regular a s l F z := by
  have hl' : (l : ℝ) * a.val ≤ s :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hlm) a.property.le).trans h
  refine product_reproduce _ (fun _ => (stride_bounds hm h).1) (fun i hi => ?_) z
  exact (polynomialIn_product F l 0 (fun _ => (stride_bounds hl hl').1) hi).mono hlm

theorem centered_weights (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s) {w : ℂ} (hw : ‖w‖ ≤ s) :
    (∑ i ∈ range (m + 1), ‖weight m 0 (stride a s m) w i‖) ≤ cost ^ m := by
  apply weights_le hm h
  intro j hj
  exact (norm_sub_le _ _).trans ((add_le_add hw (node_grid hm h hj).2).trans_eq (two_mul s).symm)

theorem regular_bound (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s) (hM : 0 ≤ M)
    (hF : ∀ y : ι → ℂ, (∀ i, y i ∈ Grid a s) → ‖F y‖ ≤ M)
    (hz : ∀ i, ‖z i‖ ≤ s) : ‖regular a s m F z‖ ≤ dimensionCost ι ^ m * M := by
  have hB : 0 ≤ cost ^ m := zero_le_one.trans (one_le_pow₀ one_le_cost)
  have hb := product_bound (u := (0 : ι → ℝ)) (S := fun _ => Grid a s)
    (d := fun _ => stride a s m) hB hM (fun _ _ hj => node_grid hm h hj) hF
    univ.nodup_toList (z := z) (fun i _ => centered_weights hm h (hz i)) (by simp)
  rw [length_toList, card_univ, ← pow_mul, pow_mul'] at hb
  exact hb

theorem Sections.error (hF : Sections a s R M F)
    (hR : 0 < R) (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hs : s ≤ q * R)
    (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s) (hz : ∀ i, z i ∈ Grid a s) :
    ‖regular a s m F z - F z‖ ≤ Fintype.card ι * (4 * M) * (dimensionCost ι * q) ^ m := by
  have hB : 1 ≤ cost ^ m := one_le_pow₀ one_le_cost
  have he (y : ι → ℂ) (hy : ∀ i, y i ∈ Grid a s) (i : ι) :
      ‖interpolate m 0 (stride a s m) (fun w => F (update y i w)) (y i) - F y‖ ≤
        cost ^ m * (4 * M * q ^ m) := by
    obtain ⟨H, hd, hb, hH⟩ := hF y hy i
    have h0 := hH _ (hy i)
    rw [update_eq_self] at h0
    have hi : interpolate m 0 (stride a s m) (fun w => F (update y i w)) (y i) =
        interpolate m 0 (stride a s m) H (y i) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hH _ (node_grid hm h (Nat.le_of_lt_succ (mem_range.mp hj)))]
    rw [hi, ← h0]
    exact interpolation_error hR hM hq hq' hd hb hB (stride_bounds hm h).1
      (fun _ hj => (node_grid hm h hj).2.trans hs) ((hy i).2.trans hs)
      (centered_weights hm h (hy i).2)
  have hb := product_error (u := (0 : ι → ℝ)) (S := fun _ => Grid a s)
    (d := fun _ => stride a s m) hB (E := 4 * M * q ^ m) (by positivity)
    (fun _ _ hj => node_grid hm h hj) (fun _ _ hw => centered_weights hm h hw.2)
    he univ.toList hz
  rw [length_toList, card_univ, ← pow_mul, pow_mul'] at hb
  exact hb.trans_eq (by unfold dimensionCost; rw [mul_pow]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
