module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List.Basic

/-! Apply the weighted positive-window bound with arbitrarily small
slack at both ends. This retains zero weights, and avoids any condition
on a pair of points of the same sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {P N : List (Point 2)}

private theorem weighted_strict (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup)
    (r s : Point 2 → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : ∀ a ∈ P, ∀ b ∈ N, list ν z [a] [b] < r a * s b) :
    list ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod := by
  have he : ∀ᶠ j in atTop, ∀ a ∈ P, ∀ b ∈ N,
      (approximate μ j [a] [b]).re ≤ r a * s b := by
    refine (eventually_all_finite P.finite_toSet).mpr fun a ha =>
      (eventually_all_finite N.finite_toSet).mpr fun b hb' => ?_
    exact (tendsto_approximate h (nodup_pair hi ha hb')).eventually_le_const (hb a ha b hb')
  refine le_of_tendsto (tendsto_approximate h hi) ?_
  filter_upwards [he] with j hj
  have hrj := approximate_result h j
  rw [← hrj.norm_eq P N]
  exact hrj.weighted_bound P N r s hr hs hj

theorem list_weighted_bound (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup)
    (r s : Point 2 → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : ∀ a ∈ P, ∀ b ∈ N, list ν z [a] [b] ≤ r a * s b) :
    list ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp (u : Point 2 → ℝ) (A : List (Point 2)) :
      Tendsto (fun t => (A.map fun x => u x + t).prod) (𝓝[>] 0) (𝓝 (A.map u).prod) := by
    refine tendsto_list_prod (f := fun x t => u x + t) A fun x _ => ?_
    simpa only [add_zero] using ht.const_add (u x)
  refine ge_of_tendsto (((hp r P).const_mul (P.length.factorial : ℝ)).mul (hp s N)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change 0 < t at ht'
  exact weighted_strict h hi (fun x => r x + t) (fun x => s x + t)
    (fun x => add_nonneg (hr x) ht'.le) (fun x => add_nonneg (hs x) ht'.le)
    (fun a ha b hb' => (hb a ha b hb').trans_lt
      (mul_lt_mul_of_nonneg (lt_add_of_pos_right _ ht') (lt_add_of_pos_right _ ht') (hr a) (hs b)))

/-- Only weights at labels actually used have to be nonnegative. -/
theorem list_weighted_bound_on (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup)
    (r s : Point 2 → ℝ) (hr : ∀ x ∈ P, 0 ≤ r x) (hs : ∀ x ∈ N, 0 ≤ s x)
    (hb : ∀ a ∈ P, ∀ b ∈ N, list ν z [a] [b] ≤ r a * s b) :
    list ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod := by
  have he (u : Point 2 → ℝ) (A : List (Point 2)) (hu : ∀ x ∈ A, 0 ≤ u x) :
      A.map (fun x => |u x|) = A.map u := List.map_congr_left fun x hx => abs_of_nonneg (hu x hx)
  refine (list_weighted_bound h hi (fun x => |r x|) (fun x => |s x|)
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) ?_).trans_eq ?_
  · intro a ha b hb'
    rw [abs_of_nonneg (hr a ha),abs_of_nonneg (hs b hb')]
    exact hb a ha b hb'
  rw [he r P hr,he s N hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
