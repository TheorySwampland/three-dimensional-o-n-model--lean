module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Sample

/-!
# Differences at the other centers

An estimate uniform on a set of indices is stable under any list of
backward differences which preserve that set. This applies on the
initial finite box and on each face with one maximal coordinate fixed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter
open scoped Topology

variable {ι U E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def cost (a : List (ι × ℝ)) : ℝ := (a.map fun z => 1 + |z.2|).prod

omit [DecidableEq ι] in
theorem cost_pos (a : List (ι × ℝ)) : 0 < cost a := by
  induction a with
  | nil => exact one_pos
  | cons z a ih =>
    change 0 < (1 + |z.2|) * cost a
    positivity

theorem norm_on {f : (ι → ℕ) → U → E} (a : List (ι × ℝ)) (P : (ι → ℕ) → Prop)
    {C : ℝ}
    (hp : ∀ z ∈ a, ∀ n, P n → P (Function.update n z.1 (n z.1 - 1)))
    (hf : ∀ n, P n → ∀ x, ‖f n x‖ ≤ C) :
    ∀ n, P n → ∀ x, ‖Summation.applyList a f n x‖ ≤ cost a * C := by
  induction a with
  | nil => simpa [cost] using hf
  | cons z a ih =>
    intro n hn x
    have hg := ih (fun w hw => hp w (List.mem_cons_of_mem z hw))
    rw [Summation.applyList_cons, Summation.D_apply, Pi.sub_apply, Pi.smul_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hs : ‖(if 0 < n z.1 then Summation.applyList a f
        (Function.update n z.1 (n z.1 - 1)) else 0) x‖ ≤ cost a * C := by
      split
      · exact hg _ (hp z List.mem_cons_self n hn) x
      · rw [Pi.zero_apply, norm_zero]
        exact (norm_nonneg _).trans (hg n hn x)
    refine (add_le_add (hg n hn x) (mul_le_mul_of_nonneg_left hs (abs_nonneg _))).trans_eq ?_
    change _ = (1 + |z.2|) * cost a * C
    ring

theorem update_le (i : ι) (n : ι → ℕ) (j : ι) :
    Function.update n i (n i - 1) j ≤ n j := by
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    omega
  · rw [Function.update_of_ne h]

variable [Fintype ι]

/-- An axis estimate is only needed when that index is largest.
Initial indices are covered by uniform boundedness on finite boxes. -/
theorem norm_face {f : (ι → ℕ) → U → E} {i : ι} {C : ℝ} {k : ℕ}
    {a : List (ι × ℝ)} (ha : ∀ z ∈ a, z.1 ≠ i)
    (hf : ∀ n, Leads i n → k ≤ n i → ∀ x,
      ‖f n x‖ ≤ C * ((1 : ℝ) / 2) ^ (n i * Fintype.card ι))
    {n : ι → ℕ} (hn : Leads i n) (hk : k ≤ n i) (x : U) :
    ‖Summation.applyList a f n x‖ ≤
      cost a * C * ((1 : ℝ) / 2) ^ (n i * Fintype.card ι) := by
  rw [mul_assoc]
  refine norm_on a (fun m => m i = n i ∧ ∀ j, m j ≤ n i)
    ?_ ?_ n ⟨rfl,hn⟩ x
  · intro z hz m hm
    refine ⟨?_,fun j => (update_le _ m j).trans (hm.2 j)⟩
    rw [Function.update_of_ne (ha z hz).symm]; exact hm.1
  · intro m hm y
    rw [← hm.1]
    exact hf m (fun j => (hm.2 j).trans_eq hm.1.symm) (hk.trans_eq hm.1.symm) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
