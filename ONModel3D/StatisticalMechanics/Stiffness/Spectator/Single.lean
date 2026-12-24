module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Undirected
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Directed

/-! The strands of a gas of undirected edges satisfy the rules of the loop gas with
half the weight for every closed strand -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {V K : Type*} [DecidableEq V] [Fintype V] [Fintype K] {u v : K → V} {A : K → ℝ≥0∞}

/-- Half the weight of an edge for each orientation. -/
def share (A : K → ℝ≥0∞) (d : K × Bool) : ℝ≥0∞ := 2⁻¹ * A d.1

omit [Fintype V] in
theorem unit_cast (a y : V) : (unit a y : ℝ≥0∞) = if a = y then 1 else 0 := by
  by_cases h : a = y
  · simp [unit, h]
  · simp [unit, h, Ne.symm h]

omit [Fintype V] in
theorem soup_end (y : V) (H : (V → ℕ) → ℝ≥0∞) :
    soup (edgeCount u v) A (fun m => (m y : ℝ≥0∞) * H m) 0 =
      ∑ d : K × Bool, if source u v d = y then
        A d.1 * soup (edgeCount u v) A (fun m => H (m + unit y + unit (target u v d))) 0 else 0 := by
  rw [soup_mark (ν := fun m : V → ℕ => (m y : ℝ≥0∞)) fun a b => by simp]
  have h : step (edgeCount u v) (fun k => A k * (edgeCount u v k y : ℝ≥0∞)) H = fun m =>
      ∑' d : K × Bool, (if source u v d = y then A d.1 else 0) *
        H (m + unit y + unit (target u v d)) := by
    funext m
    rw [tsum_fintype, Fintype.sum_prod_type, step, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool]
    have h1 : (edgeCount u v k y : ℝ≥0∞) = (if u k = y then 1 else 0) + if v k = y then 1 else 0 := by
      rw [edgeCount, Pi.add_apply, Nat.cast_add, unit_cast, unit_cast]
    rw [h1, mul_add, add_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h1 : u k = y
      · simp [source, target, h1, edgeCount, add_assoc]
      · simp [source, h1]
    · by_cases h2 : v k = y
      · simp [source, target, h2, edgeCount, add_assoc, add_comm (unit (u k)) (unit y)]
      · simp [source, h2]
  rw [h, soup_tsum, tsum_fintype]
  simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [soup_const_mul, ite_mul, zero_mul]

omit [DecidableEq V] in
theorem even_visit (x : V) (F : (V → ℕ) → ℝ≥0∞) :
    even (fun q => (q x : ℝ≥0∞) * F q) = fun m => 2⁻¹ * ((m x : ℝ≥0∞) * even F m) := by
  funext m
  simp only [even, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  split_ifs with h
  · have hm : (m x : ℝ≥0∞) = 2 * (q x : ℝ≥0∞) := by
      rw [h]
      push_cast [Pi.add_apply]
      ring
    have h2 (a b : ℝ≥0∞) : 2⁻¹ * (2 * a * b) = a * b := by
      rw [mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [hm, h2]
    ring
  · simp

theorem open_rules (x : V) : Strand (source u v) (target u v) (share A) 2⁻¹
    (fun F => soup (edgeCount u v) A (even F) 0) x
      fun y F => soup (edgeCount u v) A (open' x y F) 0 where
  zero y := by
    have h : open' x y (fun _ => 0) = fun _ => 0 * 1 := funext fun p => by simp [open']
    rw [h, soup_const_mul, zero_mul]
  leave F := by
    rw [even_visit, soup_const_mul, soup_end, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · simp only [even_shift, share, mul_assoc]
    · exact mul_zero _
  extend y F := by
    have h : open' x y F = (fun m => if y = x then 2⁻¹ * even F m else 0) +
        fun m => 2⁻¹ * ((m y : ℝ≥0∞) * loosen x y F m) := funext fun m => open_split x y F m
    rw [h, soup_add, soup_const_mul, soup_end, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun d _ => ?_)
    · split_ifs with hy
      · rw [soup_const_mul]
      · simpa using soup_const_mul (μ := edgeCount u v) (ρ := A) (m := 0) 0 fun _ => 1
    · split_ifs with hd
      · simp only [loosen_shift, share, mul_assoc]
      · exact mul_zero _

omit [Fintype K] in
theorem additive_even : Additive fun F => soup (edgeCount u v) A (even F) 0 := by
  intro F
  have h : even F = fun m => ∑' k, F k * even (atom k) m := by
    funext m
    simp only [even, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun q => ?_
    split_ifs with hq
    · conv_lhs => rw [atom_expand F]
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun k => mul_left_comm _ _ _
    · simp
  change soup _ _ _ 0 = _
  rw [h, soup_tsum]
  exact tsum_congr fun k => soup_const_mul _ _

omit [DecidableEq V] in
theorem even_atom_zero (m : V → ℕ) : even (atom 0) m = atom 0 m := by
  rw [even, tsum_eq_single 0 fun q hq => by simp [atom, hq]]
  simp [atom, halves_zero]

/-- Gases of undirected edges with even degrees are gases of loops of weight one half. -/
theorem soup_undirected (F : (V → ℕ) → ℝ≥0∞) :
    soup (edgeCount u v) A (even F) 0 =
      soup (loopVisits (source u v))
        (fun l => 2⁻¹ * loopWeight (source u v) (target u v) (share A) l) F 0 := by
  refine eq_soup_of_strand (Λ := fun F => soup (edgeCount u v) A (even F) 0) ?_
    additive_even (fun x => open_rules x) F
  rw [funext even_atom_zero]
  refine (soup_origin (fun m k => ?_) 0).trans (by simp [atom])
  refine ite_eq_right fun h => ?_
  have := congrFun h (u k)
  simp [edgeCount, unit] at this

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
