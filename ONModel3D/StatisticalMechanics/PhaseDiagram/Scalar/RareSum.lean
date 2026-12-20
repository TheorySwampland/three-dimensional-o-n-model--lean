module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! Summability from the two terms in continuity/scalar-variance/finite.md,
lines 90–95. Group sites by the number of required failed queries. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open QuantumFieldTheory.SpinField.Critical (mem_box_norm)

theorem exists_distance (x : Site) : ∃ L : ℕ, dist x 0 = (L:ℝ) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => nndist (x i) ((0 : Site) i))
  refine ⟨(x i).natAbs, ?_⟩
  rw [dist_pi_def, hi]
  change dist (x i) (0:ℤ) = _
  rw [dist_zero_right, Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem summable_radius {θ : ℝ} (hθ : θ ∈ Set.Ico (0:ℝ) 1) (r : ℕ) :
    Summable fun m : ℕ => ((box (32*r*(2*m)^4)).card : ℝ) * θ^m := by
  let a := 1024 * (r:ℝ)
  have hs (n : ℕ) := summable_pow_mul_geometric_of_norm_lt_one n
    (by rw [Real.norm_of_nonneg hθ.1]; exact hθ.2 : ‖θ‖ < 1)
  refine ((((hs 12).mul_left (a^3)).add ((hs 8).mul_left (3*a^2))).add
    (((hs 4).mul_left (3*a)).add (hs 0))).congr fun m => ?_
  rw [Pressure.box_card]
  push_cast
  unfold a
  ring

theorem summable_of_rare {g : Site → ℝ} {C : ℝ} (hC : C ∈ Set.Ico (0:ℝ) 1) (r : ℕ)
    (h : ∀ x : Site, ∀ L : ℕ, dist x 0 = (L:ℝ) → 2*r ≤ L → ∃ k : ℕ,
      0 < k ∧ L < 32*r*k^4 ∧ 0 ≤ g x ∧
      g x ≤ 2 * Real.exp (-(k:ℝ)) + C^((k+1)/2)) : Summable (fun x => |g x|) := by
  let U (m : ℕ) := box (32*r*(2*m)^4)
  let f (m : ℕ) := 2 * Real.exp (-(m:ℝ)) + C^m
  have hf (m : ℕ) : 0 ≤ f m :=
    add_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (pow_nonneg hC.1 _)
  have hsum : Summable (fun m : ℕ => ((U m).card:ℝ) * f m) := by
    have he : Real.exp (-1) ∈ Set.Ico (0:ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by norm_num)⟩
    refine (((summable_radius he r).mul_left 2).add (summable_radius hC r)).congr fun m => ?_
    rw [← Real.exp_natCast_mul, mul_neg_one]
    unfold U f
    ring
  have assign (x : Site) (hx : x ∉ box (2*r)) : ∃ m, x ∈ U m ∧ |g x| ≤ f m := by
    obtain ⟨L, hL⟩ := exists_distance x
    have hr : 2*r ≤ L := by
      rw [mem_box_norm, ← dist_zero_right, hL, Nat.cast_le] at hx
      omega
    obtain ⟨k, _, hk, hn, hub⟩ := h x L hL hr
    let m := (k+1)/2
    refine ⟨m, ?_, ?_⟩
    · rw [show U m = box (32*r*(2*m)^4) from rfl, mem_box_norm, ← dist_zero_right,
        hL, Nat.cast_le]
      exact hk.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold m; omega) _))
    · rw [abs_of_nonneg hn]
      exact hub.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (Nat.cast_le.mpr (by unfold m; omega)))) zero_le_two) _)
  choose! j hj hbound using assign
  refine summable_of_sum_le (c := (∑' m, ((U m).card:ℝ) * f m) +
    ∑ x ∈ box (2*r), |g x|) (fun _ => abs_nonneg _) ?_
  intro S
  let T := S \ box (2*r)
  have hT (x) (hx : x ∈ T) : x ∉ box (2*r) := (Finset.mem_sdiff.mp hx).2
  have hsub : S ⊆ T ∪ box (2*r) := by
    intro x hx
    by_cases hmem : x ∈ box (2*r)
    · exact Finset.mem_union_right _ hmem
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hmem⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans ?_
  rw [Finset.sum_union (Finset.disjoint_left.mpr fun x hx => hT x hx)]
  refine add_le_add_left ?_ _
  have hm : ∀ x ∈ T, j x ∈ T.image j := fun _ hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (hsum.sum_le_tsum (T.image j) fun m _ => mul_nonneg (Nat.cast_nonneg _) (hf m))
  refine Finset.sum_le_sum fun m _ => ?_
  let V := T.filter fun x => j x = m
  have hv : V ⊆ U m := by
    intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    exact he ▸ hj x (hT x hx)
  refine (Finset.sum_le_card_nsmul V _ (f m) ?_).trans ?_
  · intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    exact he ▸ hbound x (hT x hx)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hv)) (hf m)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
