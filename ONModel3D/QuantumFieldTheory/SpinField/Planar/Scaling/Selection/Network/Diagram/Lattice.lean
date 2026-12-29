module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Start
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Choice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball

/-! The limiting forest margins give separated lattice boxes for all
children of a branch and for all roots. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice

open Critical Filter StatisticalMechanics Stress QFTInfra.Foundation
open StatisticalMechanics.Stiffness.Walk (mem_ball)
open scoped Topology

variable {s : Shape} {B : ℕ} {A : ℝ} {a : ℕ → Spacing} {x : Data s}
    {D : Finset (Branch s)}

private theorem position_sub (b : Spacing) (u v : Site) :
    position b (u - v) = position b u - position b v := by
  funext j
  simp only [position, Pi.sub_apply, Int.cast_sub, mul_sub]

private theorem position_radius_le (b : Spacing) (u v : Site) :
    radius (position b u - position b v) ≤ 2 * (b.val * dist u v) := by
  rw [← position_sub, dist_eq_norm]
  change radius (b.val • Current.Lattice.PointSplitting.displacement (u - v)) ≤ _
  rw [Stress.Geometry.radius_smul b.property.le]
  calc
    _ ≤ b.val * (2 * ‖u - v‖) := mul_le_mul_of_nonneg_left
      (Current.Lattice.PointSplitting.radius_le_norm (u - v)) b.property.le
    _ = _ := by ring

private theorem radius_limit (ha : Vanishing a) (i j : Branch s) :
    Tendsto (fun n => radius (position (a n) (origin (a n) x i) -
      position (a n) (origin (a n) x j))) atTop
      (𝓝 (radius (center x (first i) - center x (first j)))) :=
  (Collision.radius_continuous.tendsto _).comp
    ((origin_limit (x := x) ha i).sub (origin_limit (x := x) ha j))

private theorem child_boxes (ha : Vanishing a) (hA : 100 < A) (hB : A ^ 2 < (B : ℝ)) :
    ∀ᶠ n in atTop, ∀ i j : Branch s, j ∈ Forest.children A B x D (some i) →
      move (origin (a n) x j - origin (a n) x i) (box (4 * stop B (a n) x j)) ⊆
        box (start B (a n) x i - 1) := by
  have hA' : 1 < A := by linarith only [hA]
  have hBr : 0 < (B : ℝ) := (sq_nonneg A).trans_lt hB
  have hB' : 0 < B := by exact_mod_cast hBr
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hj : j ∈ Forest.children A B x D (some i)
  · have hm := Forest.child_margin hA' hB hj
    rw [radius_distance_comm (center x (first i)) (center x (first j))] at hm
    have hsmall : radius (center x (first j) - center x (first i)) +
        4 * size B x (last j) < size B x (first i) := by
      have hmul : 4 * size B x (last j) ≤ A * size B x (last j) :=
        mul_le_mul_of_nonneg_right (by linarith only [hA]) (positive hBr x (last j)).le
      exact (add_le_add le_rfl hmul).trans_lt
        (hm.trans (div_lt_self (positive hBr x (first i)) hA'))
    have hlim := ((radius_limit (x := x) ha j i).add ((stop_limit (x := x) ha hB' j).const_mul
      (4 : ℝ))).add ha
    have he := hlim.eventually_lt (start_limit (x := x) ha hB' i) (by simpa using hsmall)
    filter_upwards [he, eventually_positive (x := x) ha hB'] with n hn hpos _ z hz
    let b := a n
    let u := origin b x j - origin b x i
    let r := stop B b x j
    let t := start B b x i
    obtain ⟨v, hv, hvz⟩ := Finset.mem_map.mp hz
    change u + v = z at hvz
    have hnorm : b.val * ‖u‖ ≤ radius (position b (origin b x j) - position b (origin b x i)) := by
      rw [← position_sub]
      exact (Current.Lattice.Layer.norm_position b u).trans (Collision.norm_le_radius _)
    have hroom : ‖u‖ + 4 * (r : ℝ) + 1 < (t : ℝ) := by
      apply (mul_lt_mul_iff_right₀ b.property).mp
      calc
        _ ≤ radius (position b (origin b x j) - position b (origin b x i)) +
              4 * (b.val * (r : ℝ)) + b.val := by nlinarith only [hnorm]
        _ < _ := by simpa only [mul_comm (t : ℝ)] using hn
    rw [← hvz, mem_box_norm, Nat.cast_sub (hpos i).1, Nat.cast_one]
    refine (norm_add_le u v).trans ?_
    have hv' := mem_box_norm.mp hv
    change ‖v‖ ≤ ((4 * r : ℕ) : ℝ) at hv'
    push_cast at hv'
    linarith only [hroom, hv']
  · exact Eventually.of_forall fun _ h => (hj h).elim

private theorem siblings_distance (ha : Vanishing a) (hA : 100 < A) (hB : A ^ 2 < (B : ℝ))
    (hx : Valid A B x) :
    ∀ᶠ n in atTop, ∀ (p : Option (Branch s)) (i j : Branch s),
      i ∈ Forest.children A B x D p → j ∈ Forest.children A B x D p → i ≠ j →
      4 * (stop B (a n) x i : ℝ) + 4 * (stop B (a n) x j : ℝ) <
        dist (origin (a n) x i) (origin (a n) x j) := by
  have hB' : 0 < B := by exact_mod_cast (sq_nonneg A).trans_lt hB
  refine eventually_all.mpr fun p => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i ∈ Forest.children A B x D p ∧ j ∈ Forest.children A B x D p ∧ i ≠ j
  · have hm := Forest.sibling_margin hx (by linarith only [hA]) hB h.1 h.2.1 h.2.2
      (u := 8) (v := 8) (by linarith only [hA]) (by linarith only [hA])
    have ht := ((stop_limit (x := x) ha hB' i).const_mul (8 : ℝ)).add
      ((stop_limit (x := x) ha hB' j).const_mul (8 : ℝ))
    filter_upwards [ht.eventually_lt (radius_limit (x := x) ha i j) hm] with n hn _ _ _
    have hd := hn.trans_le (position_radius_le (a n) (origin (a n) x i) (origin (a n) x j))
    apply (mul_lt_mul_iff_left₀ (a n).property).mp
    nlinarith only [hd]
  · exact Eventually.of_forall fun _ hi hj hij => (h ⟨hi, hj, hij⟩).elim

private theorem boxes_disjoint {u v : Site} {r q : ℕ} (h : (r : ℝ) + q < dist u v) :
    Disjoint (move u (box r)) (move v (box q)) := by
  refine Finset.disjoint_left.mpr fun z hu hv => ?_
  have ht := dist_triangle u z v
  rw [dist_comm u z] at ht
  exact h.not_ge (ht.trans (add_le_add (mem_ball.mp hu) (mem_ball.mp hv)))

/-- On every vanishing mesh the lattice starts and stops are positive,
the root boxes are disjoint, and every family of recentered child boxes
is disjoint within the strict parent interior. -/
theorem eventually_geometry (ha : Vanishing a) (hA : 100 < A) (hB : A ^ 2 < (B : ℝ))
    (hx : Valid A B x) (D : Finset (Branch s)) :
    ∀ᶠ n in atTop,
      (∀ i : Branch s, 0 < start B (a n) x i ∧ 0 < stop B (a n) x i) ∧
      (∀ p : Branch s,
        Set.PairwiseDisjoint (Forest.children A B x D (some p) : Set (Branch s)) (fun i =>
          move (origin (a n) x i - origin (a n) x p) (box (4 * stop B (a n) x i)))) ∧
      (∀ p i : Branch s, i ∈ Forest.children A B x D (some p) →
        move (origin (a n) x i - origin (a n) x p) (box (4 * stop B (a n) x i)) ⊆
          box (start B (a n) x p - 1)) ∧
      Set.PairwiseDisjoint (Forest.roots A B x D : Set (Branch s)) (fun i =>
        move (origin (a n) x i) (box (4 * stop B (a n) x i))) := by
  have hB' : 0 < B := by exact_mod_cast (sq_nonneg A).trans_lt hB
  filter_upwards [eventually_positive (x := x) ha hB', child_boxes (D := D) ha hA hB,
    siblings_distance (D := D) ha hA hB hx] with n hp hc hs
  refine ⟨hp, ?_, hc, ?_⟩
  · intro p i hi j hj hij
    apply boxes_disjoint
    simpa only [dist_sub_right, Nat.cast_mul, Nat.cast_ofNat] using hs (some p) i j hi hj hij
  · intro i hi j hj hij
    apply boxes_disjoint
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hs none i j hi hj hij

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice
