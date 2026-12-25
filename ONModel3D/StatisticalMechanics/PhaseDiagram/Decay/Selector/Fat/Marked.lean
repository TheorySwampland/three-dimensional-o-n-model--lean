module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Crowd

/-! The product of Newton edges on a single circle with two fixed roots.
Summing over all the other marks contributes at most one factorial, independently
of the number and the widths of their tubes, non-gaussianity/nullcone/weight.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open Tube (places mem_places)
open Selector.Circle (wheels mem_wheels mem_movers mover_mem)
open scoped Classical ENNReal Topology

variable {α : ℝ} {H : ℕ → ℝ} {D b g : ℕ} {V ι : Type} [Fintype V] {q : ι → ℕ}
  {s : V → ι} {e f : V} {z : V → Cell}

theorem wheels_singleton [DecidableEq V] (v : V) : wheels {v} = {1} := by
  ext σ
  rw [mem_wheels, mem_singleton]
  constructor
  · intro h
    ext u
    by_cases hu : u = v
    · subst u
      exact mem_singleton.mp (mover_mem h.1 (mem_singleton_self _))
    · exact mem_movers.mp h.1 u (by simpa using hu)
  · rintro rfl
    refine ⟨mem_movers.mpr fun _ _ => rfl, ?_⟩
    rw [coe_singleton]
    exact ⟨by simp, by simp⟩

theorem ring_two [DecidableEq V] (g : ℕ) (z : V → Cell) (hef : e ≠ f) :
    ring (near g) z {e, f} = near g (z e) (z f) ^ 2 := by
  rw [ring, sum_wheels (show e ∉ ({f} : Finset V) by simpa using hef) (singleton_nonempty f),
    sum_singleton, wheels_singleton, sum_singleton, mul_one, prod_pair hef, Equiv.swap_apply_left,
    Equiv.swap_apply_right, near_comm g (z f), sq]

theorem circle_le_ring [DecidableEq V] [Nontrivial V] (T : Soup α H D b)
    (hz : Apart z) (hc : ∀ v, z v ∈ cube D g) :
    circle (T.mass g V) z ≤ |H (Fintype.card V)| * (side g ^ 3) ^ Fintype.card V *
      ring (near g) z univ := by
  have h1 : wheels (univ : Finset V) = cycles V := by
    exact congrArg (fun i => @wheels V _ i univ) (Subsingleton.elim _ _)
  rw [circle, ring, h1, mul_sum]
  refine sum_le_sum fun σ hσ => (T.bound _ _ z σ hz hc (wheel_one hσ).2).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, mul_assoc]
  have h2 := side_pos g
  have h3 : 0 ≤ ∏ v, near g (z v) (z (σ v)) := prod_nonneg fun v _ => near_nonneg _ _ _
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-- Each mark with its normalization and its cell volume. -/
def unitCost (α : ℝ) (q : ι → ℕ) (s : V → ι) (g : ℕ) (v : V) :=
  pace α q s v * side g ^ 3

omit [Fintype V] in
theorem unitCost_nonneg (hα : 0 < α) (q : ι → ℕ) (s : V → ι) (g : ℕ) (v : V) :
    0 ≤ unitCost α q s g v :=
  mul_nonneg (pace_nonneg hα _ _ _) (pow_nonneg (side_pos g).le _)

omit [Fintype V] in
theorem unitCost_sum (hα : 0 < α) (h1 : ∀ v, 1 ≤ q (s v)) (h2 : ∀ v, 2 * q (s v) ≤ g)
    (v : V) (x y : Cell) :
    unitCost α q s g v * ∑ z ∈ tube g (q (s v)) y, near g x z ≤ (α * Real.log 2)⁻¹ * 300 := by
  have h3 := pace_le hα (s := s) (v := v) (h1 v) (h2 v)
  refine (mul_le_mul_of_nonneg_right h3 (sum_nonneg fun _ _ => near_nonneg _ _ _)).trans ?_
  rw [mul_assoc]
  have := Real.log_pos one_lt_two
  exact mul_le_mul_of_nonneg_left (near_sum (h2 v) _ _) (by positivity)

/-- The constant for inserting one more mark on a circle. -/
def insertion (α : ℝ) := 2 * ((α * Real.log 2)⁻¹ * 300)

theorem marked_sum [DecidableEq V] [Nontrivial V] (T : Soup α H D b)
    (h1 : ∀ v, 1 ≤ q (s v)) (h2 : ∀ v, 2 * q (s v) ≤ g) (hef : e ≠ f) (x : V → Cell)
    (hD : ∀ v, ∀ y ∈ tube g (q (s v)) (x v), y ∈ cube D g) :
    let A := (univ : Finset V) \ {e, f}
    let B := fun v => tube g (q (s v)) (x v)
    (∑ z ∈ places B A x, if Apart z then
       (∏ v ∈ A, pace α q s v) * circle (T.mass g V) z else 0) ≤
      |H (Fintype.card V)| * side g ^ 6 *
        (near g (x e) (x f) ^ 2 * (insertion α ^ A.card * ((2 : ℕ).ascFactorial A.card : ℝ))) := by
  intro A B
  let S : Finset V := {e, f}
  have hS : S.Nontrivial := ⟨e, mem_insert_self _ _, f, mem_insert_of_mem (mem_singleton_self _), hef⟩
  have hd : Disjoint S A := disjoint_sdiff_self_right
  have h3 := ring_sum (near_nonneg g) (near_comm g) (near_mul g)
    (unitCost_nonneg T.pos q s g) (s := B) (fun v y => unitCost_sum T.pos h1 h2 v y (x v)) hS hd x
  have h4 : S.card = 2 := card_pair hef
  have h5 : S ∪ A = univ := union_sdiff_of_subset (subset_univ _)
  have h6 : Fintype.card V = A.card + 2 := by
    have := card_union_of_disjoint hd
    rw [h5, card_univ, h4] at this
    omega
  rw [h4, h5, ring_two g x hef] at h3
  have hs := side_pos g
  have h7 := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ |H (Fintype.card V)| * side g ^ 6 by positivity)
  refine le_trans ?_ h7
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun z hz => ?_
  have h8 : 0 ≤ ∏ v ∈ A, pace α q s v := prod_nonneg fun _ _ => pace_nonneg T.pos _ _ _
  by_cases ha : Apart z
  · have hc : ∀ v, z v ∈ cube D g := fun v => hD v _ (by
      by_cases hv : v ∈ A
      · exact (mem_places.mp hz v).1 hv
      · rw [(mem_places.mp hz v).2 hv]; exact self_mem_tube)
    rw [ite_eq_left ha, ite_eq_left (ha.injective.injOn (s := (univ : Finset V)))]
    refine (mul_le_mul_of_nonneg_left (circle_le_ring T ha hc) h8).trans_eq ?_
    have hu : ∏ v ∈ A, unitCost α q s g v =
        (∏ v ∈ A, pace α q s v) * (side g ^ 3) ^ A.card := by
      simp only [unitCost, prod_mul_distrib, prod_const]
    rw [hu, h6, pow_add]
    ring
  · rw [ite_eq_right ha]
    have h9 : 0 ≤ ∏ v ∈ A, unitCost α q s g v := prod_nonneg fun _ _ => unitCost_nonneg T.pos _ _ _ _
    exact mul_nonneg (by positivity) (mul_nonneg h9 (ite_nonneg (ring_nonneg (near_nonneg _) _ _) le_rfl))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
