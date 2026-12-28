module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition

/-!
# Separation of a current and several spins

The gap of a point is its distance to the nearest other point, cut off
at one. The lattice bound of S21 (3) has one power of the gap for each
slot. Adding the lattice spacing to the gap keeps it finite when several
slots occupy the same site.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical.Interaction QFTInfra.Foundation

variable {n : ℕ} {x y : Config 2 n} {i j : Fin n} {a r : ℝ} {α : Fin n → ℝ}

/-- The distance of two different points, at most one. -/
def separation (x : Config 2 n) (i j : Fin n) : ℝ :=
  if j = i then 1 else min 1 ‖x i - x j‖

/-- Distance to the nearest other point. It is one for a single point. -/
def gap (x : Config 2 n) (i : Fin n) : ℝ :=
  Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ (separation x i)

theorem gap_le_separation (x : Config 2 n) (i j : Fin n) : gap x i ≤ separation x i j :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem gap_le_one (x : Config 2 n) (i : Fin n) : gap x i ≤ 1 :=
  (gap_le_separation x i i).trans_eq (ite_eq_left rfl)

theorem gap_le (x : Config 2 n) (h : j ≠ i) : gap x i ≤ ‖x i - x j‖ :=
  (gap_le_separation x i j).trans ((ite_eq_right h).trans_le (min_le_right _ _))

theorem le_gap (hr : r ≤ 1) (h : ∀ j, j ≠ i → r ≤ ‖x i - x j‖) : r ≤ gap x i := by
  refine (Finset.le_inf'_iff _ _).mpr fun j _ => ?_
  unfold separation
  split_ifs with hj
  · exact hr
  · exact le_min hr (h j hj)

theorem exists_gap (x : Config 2 n) (i : Fin n) : ∃ j, gap x i = separation x i j := by
  obtain ⟨j, _, h⟩ := Finset.exists_mem_eq_inf' ⟨i, Finset.mem_univ i⟩ (separation x i)
  exact ⟨j, h⟩

theorem gap_nonneg (x : Config 2 n) (i : Fin n) : 0 ≤ gap x i :=
  le_gap zero_le_one fun _ _ => norm_nonneg _

theorem gap_pos (hx : Function.Injective x) (i : Fin n) : 0 < gap x i := by
  obtain ⟨j, h⟩ := exists_gap x i
  rw [h, separation]
  split_ifs with hj
  · exact one_pos
  · exact lt_min one_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hj (hx he).symm))

theorem continuous_gap (i : Fin n) : Continuous fun x : Config 2 n => gap x i := by
  refine Continuous.finset_inf'_apply _ fun j _ => ?_
  unfold separation
  split_ifs <;> fun_prop

/-- Moving each point by at most a changes a gap by at most 2a. -/
theorem gap_shift (ha : 0 ≤ a) (h : ∀ i, ‖x i - y i‖ ≤ a) (i : Fin n) :
    gap y i ≤ gap x i + 2 * a := by
  rw [← sub_le_iff_le_add]
  refine le_gap (by linarith [gap_le_one y i]) fun j hj => ?_
  have hy := gap_le y hj
  have he : y i - y j = (x i - x j) - (x i - y i) + (x j - y j) := by abel
  have ht : ‖y i - y j‖ ≤ ‖x i - x j‖ + ‖x i - y i‖ + ‖x j - y j‖ := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  linarith [h i, h j]

/-- One inverse power per slot, regular at coincident points. -/
def coarse (a : ℝ) (α : Fin n → ℝ) (x : Config 2 n) : ℝ := ∏ i, (a + gap x i) ^ (-α i)

/-- The same product without the lattice spacing. -/
def weight (α : Fin n → ℝ) (x : Config 2 n) : ℝ := ∏ i, gap x i ^ (-α i)

theorem weight_nonneg (α : Fin n → ℝ) (x : Config 2 n) : 0 ≤ weight α x :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg (gap_nonneg x i) _

theorem coarse_nonneg (ha : 0 ≤ a) (α : Fin n → ℝ) (x : Config 2 n) : 0 ≤ coarse a α x :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg (add_nonneg ha (gap_nonneg x i)) _

theorem measurable_weight (α : Fin n → ℝ) : Measurable (weight α) :=
  Finset.measurable_fun_prod _ fun i _ => (continuous_gap i).measurable.pow_const _

theorem coarse_le_weight (ha : 0 ≤ a) (hα : ∀ i, 0 ≤ α i) (hx : Function.Injective x) :
    coarse a α x ≤ weight α x := by
  refine Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (add_nonneg ha (gap_nonneg x i)) _)
    fun i _ => ?_
  exact Real.rpow_le_rpow_of_nonpos (gap_pos hx i) (le_add_of_nonneg_left ha)
    (neg_nonpos.mpr (hα i))

/-- Any choice of cell representatives gives the same bound up to a constant. -/
theorem coarse_shift (ha : 0 < a) (hα : ∀ i, 0 ≤ α i) (h : ∀ i, ‖x i - y i‖ ≤ a) :
    coarse a α x ≤ 3 ^ (∑ i, α i) * coarse a α y := by
  rw [Real.rpow_sum_of_pos three_pos, coarse, coarse, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀
    (fun i _ => Real.rpow_nonneg (add_nonneg ha.le (gap_nonneg x i)) _) fun i _ => ?_
  have hp : 0 < a + gap y i := add_pos_of_pos_of_nonneg ha (gap_nonneg y i)
  have hs : (a + gap y i) / 3 ≤ a + gap x i := by
    linarith [gap_shift ha.le h i, gap_nonneg x i]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hs (neg_nonpos.mpr (hα i))).trans_eq ?_
  rw [Real.div_rpow hp.le three_pos.le, Real.rpow_neg three_pos.le, div_inv_eq_mul, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
