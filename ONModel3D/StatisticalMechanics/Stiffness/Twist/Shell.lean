module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Counting lattice sites by their maximum norm. The number of sites on a
shell grows quadratically, so the inverse fourth power is summable with a tail
of the order of the inverse radius, and the inverse square grows linearly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

/-- One plus the maximum norm of a site. -/
def weight (x : Site) : ℝ := 1 + ‖x‖

theorem one_le_weight (x : Site) : 1 ≤ weight x := le_add_of_nonneg_right (norm_nonneg x)

theorem weight_pos (x : Site) : 0 < weight x := zero_lt_one.trans_le (one_le_weight x)

theorem weight_neg (x : Site) : weight (-x) = weight x := by rw [weight, norm_neg, weight]

/-- The cube of all sites of maximum norm at most `n`. -/
def cube (n : ℕ) : Finset Site := Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

theorem mem_cube {n : ℕ} {x : Site} : x ∈ cube n ↔ ‖x‖ ≤ n := by
  rw [cube, Finset.mem_Icc, pi_norm_le_iff_of_nonneg n.cast_nonneg]
  simp only [Pi.le_def, ← forall_and, Int.norm_eq_abs, abs_le]
  exact forall_congr' fun i => and_congr (by exact_mod_cast Iff.rfl) (by exact_mod_cast Iff.rfl)

theorem card_cube (n : ℕ) : (cube n).card = (2 * n + 1)^3 := by
  rw [cube, Pi.card_Icc]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

theorem cube_mono (n : ℕ) : cube n ⊆ cube (n+1) := fun x hx =>
  mem_cube.mpr ((mem_cube.mp hx).trans (by exact_mod_cast n.le_succ))

theorem norm_eq_natCast (x : Site) : ∃ n : ℕ, ‖x‖ = n := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
    (fun i => ‖x i‖₊)
  refine ⟨(x i).natAbs, ?_⟩
  rw [Pi.norm_def, hi, coe_nnNorm, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

theorem norm_of_shell {n : ℕ} {x : Site} (hx : x ∈ cube (n+1) \ cube n) : ‖x‖ = n+1 := by
  rw [Finset.mem_sdiff, mem_cube, mem_cube] at hx
  obtain ⟨m,hm⟩ := norm_eq_natCast x
  rw [hm] at hx ⊢
  have h1 : m ≤ n+1 := by exact_mod_cast hx.1
  have h2 : n < m := by exact_mod_cast not_le.mp hx.2
  exact_mod_cast le_antisymm h1 h2

theorem card_shell_le (n : ℕ) : ((cube (n+1) \ cube n).card : ℝ) ≤ 26 * ((n:ℝ) + 2)^2 := by
  rw [Finset.card_sdiff_of_subset (cube_mono n),
    Nat.cast_sub (Finset.card_le_card (cube_mono n)), card_cube, card_cube]
  push_cast
  nlinarith only [n.cast_nonneg (α := ℝ), sq_nonneg (n:ℝ)]

theorem sum_shell_le (n : ℕ) (g : ℝ → ℝ) (hg : 0 ≤ g (n+1)) :
    ∑ x ∈ cube (n+1) \ cube n, g ‖x‖ ≤ 26 * ((n:ℝ) + 2)^2 * g (n+1) := by
  rw [Finset.sum_congr rfl fun x hx => congrArg g (norm_of_shell hx), Finset.sum_const,
    nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_shell_le n) hg

/-- The inverse square of the radius sums to a linear function of the size. -/
theorem sum_inv_sq_le (n : ℕ) : ∑ x ∈ cube n, (weight x ^ 2)⁻¹ ≤ 26 * ((n:ℝ) + 1) := by
  induction n with
  | zero =>
    have h : cube 0 = {0} := by
      ext x
      rw [mem_cube, Nat.cast_zero, norm_le_zero_iff, Finset.mem_singleton]
    rw [h, Finset.sum_singleton, weight, norm_zero]
    norm_num
  | succ n ih =>
    rw [← Finset.sum_sdiff (cube_mono n)]
    have h := sum_shell_le n (fun r => ((1+r)^2)⁻¹) (by positivity)
    have he : 26 * ((n:ℝ) + 2)^2 * ((1+((n:ℝ)+1))^2)⁻¹ = 26 := by
      rw [show 1+((n:ℝ)+1) = n+2 by ring]
      field_simp
    refine (add_le_add (h.trans_eq he) ih).trans_eq ?_
    push_cast
    ring

private theorem step_le {s : ℝ} (hs : 0 < s) :
    26 * (s+1)^2 * ((s+1)^4)⁻¹ ≤ 26 * (1/s - 1/(s+1)) := by
  have h1 : 26 * (s+1)^2 * ((s+1)^4)⁻¹ = 26 * (1/(s+1)^2) := by field_simp
  have h2 : 1/s - 1/(s+1) = 1/(s*(s+1)) := by
    field_simp
    ring
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by norm_num)
  nlinarith only [hs]

theorem sum_tail_le {R : ℕ} (hR : 0 < R) (n : ℕ) :
    ∑ x ∈ cube (R-1+n) \ cube (R-1), (weight x ^ 4)⁻¹ ≤ 26 * (1/(R:ℝ) - 1/((R:ℝ)+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : cube (R-1+(n+1)) \ cube (R-1) =
        (cube (R-1+n+1) \ cube (R-1+n)) ∪ (cube (R-1+n) \ cube (R-1)) := by
      have h2 : cube (R-1) ⊆ cube (R-1+n) := fun x hx =>
        mem_cube.mpr ((mem_cube.mp hx).trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))
      rw [Finset.sdiff_union_sdiff_cancel (cube_mono (R-1+n)) h2, Nat.add_assoc]
    have hd : Disjoint (cube (R-1+n+1) \ cube (R-1+n)) (cube (R-1+n) \ cube (R-1)) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [hs, Finset.sum_union hd]
    have h := sum_shell_le (R-1+n) (fun r => ((1+r)^4)⁻¹) (by positivity)
    have hr : (((R-1+n : ℕ)) : ℝ) = R - 1 + n := by
      rw [Nat.cast_add, Nat.cast_sub hR, Nat.cast_one]
    rw [hr] at h
    have hp : (0:ℝ) < R := by exact_mod_cast hR
    have hn := n.cast_nonneg (α := ℝ)
    have he : 26 * ((R:ℝ) - 1 + n + 2)^2 * ((1+((R:ℝ)-1+n+1))^4)⁻¹ ≤
        26 * (1/((R:ℝ)+n) - 1/((R:ℝ)+(n+1))) := by
      have hs := step_le (show 0 < (R:ℝ)+n by positivity)
      rwa [show 1+((R:ℝ)-1+n+1) = R+n+1 by ring, show (R:ℝ)-1+n+2 = R+n+1 by ring, ← add_assoc]
    refine (add_le_add (h.trans he) ih).trans_eq ?_
    push_cast
    ring

private theorem finite_tail {R : ℕ} (hR : 0 < R) (S : Finset Site) :
    ∑ x ∈ S, (if (R:ℝ) ≤ ‖x‖ then (weight x ^ 4)⁻¹ else 0) ≤ 26 / R := by
  have hp : (0:ℝ) < R := by exact_mod_cast hR
  have h0 (x : Site) : 0 ≤ if (R:ℝ) ≤ ‖x‖ then (weight x ^ 4)⁻¹ else 0 := by
    split_ifs
    · exact inv_nonneg.mpr (pow_nonneg (weight_pos x).le 4)
    · rfl
  obtain ⟨n,hn⟩ : ∃ n : ℕ, S ⊆ cube (R-1+n) := by
    obtain ⟨n,hn⟩ := exists_nat_ge (∑ x ∈ S, ‖x‖)
    refine ⟨n, fun x hx => mem_cube.mpr ?_⟩
    have h1 := (Finset.single_le_sum (f := fun x : Site => ‖x‖) (fun y _ => norm_nonneg y) hx).trans hn
    refine h1.trans ?_
    push_cast
    linarith [(R-1).cast_nonneg (α := ℝ)]
  rw [← Finset.sum_filter]
  have hs : S.filter (fun x => (R:ℝ) ≤ ‖x‖) ⊆ cube (R-1+n) \ cube (R-1) := fun x hx => by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hn h1, fun h => ?_⟩
    have h3 := h2.trans (mem_cube.mp h)
    have h4 : R ≤ R-1 := by exact_mod_cast h3
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ =>
    inv_nonneg.mpr (pow_nonneg (weight_pos x).le 4)).trans ((sum_tail_le hR n).trans ?_)
  rw [div_eq_mul_one_div (26:ℝ)]
  refine mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)

/-- The tail of the inverse fourth power beyond radius `R`. -/
theorem tail_le {R : ℕ} (hR : 0 < R) :
    Summable (fun x : Site => if (R:ℝ) ≤ ‖x‖ then (weight x ^ 4)⁻¹ else 0) ∧
      ∑' x : Site, (if (R:ℝ) ≤ ‖x‖ then (weight x ^ 4)⁻¹ else 0) ≤ 26 / R := by
  have h0 (x : Site) : 0 ≤ if (R:ℝ) ≤ ‖x‖ then (weight x ^ 4)⁻¹ else 0 := by
    split_ifs
    · exact inv_nonneg.mpr (pow_nonneg (weight_pos x).le 4)
    · rfl
  exact ⟨summable_of_sum_le h0 (finite_tail hR),
    Real.tsum_le_of_sum_le h0 (finite_tail hR)⟩

theorem summable_inv_four : Summable (fun x : Site => (weight x ^ 4)⁻¹) := by
  refine ((tail_le one_pos).1.add (summable_of_ne_finset_zero (s := {(0:Site)})
    (f := fun x : Site => if x = 0 then (1:ℝ) else 0) fun x hx => ite_eq_right
      (Finset.notMem_singleton.mp hx))).congr fun x => ?_
  by_cases h : x = 0
  · subst h
    simp [weight]
  · have h1 : ((1:ℕ):ℝ) ≤ ‖x‖ := by
      obtain ⟨m,hm⟩ := norm_eq_natCast x
      rw [hm]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h0 => h (norm_eq_zero.mp (by rw [hm,h0]; simp))
    rw [ite_eq_left h1, ite_eq_right h, add_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
