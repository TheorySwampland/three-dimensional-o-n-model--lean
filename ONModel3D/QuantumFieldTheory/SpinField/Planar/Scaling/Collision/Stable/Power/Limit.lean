module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power.Euler
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power.Step
import Mathlib.Tactic.FieldSimp

/-! For each label use m linear factors of weight c/m. Marking a fixed
number of slots changes each multiplicity by a bounded amount. The exact
recursion for the remaining slots yields the divided power in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power

open Filter
open scoped Topology

variable {I J : Type} {F : Data I}

private theorem full (hs : Symmetric F) (l : List (Factor I)) (hl : ∀ b ∈ l, b.2.1 = true)
    (p n : List I) (h : n.length ≤ p.length) : gen F l p n = F p n := by
  induction l generalizing p with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨hb, ht⟩ := List.forall_mem_cons.mp hl
    rcases b with ⟨a, b, u⟩
    change b = true at hb
    subst b
    have h' : n.length < (u :: p).length := by simp only [List.length_cons]; omega
    rw [gen, ih ht p h, ih ht (u :: p) h'.le, hs.neutral _ _ h'.ne', mul_zero, add_zero]

private theorem weight (c : ℂ) (d : ℕ) :
    Tendsto (fun m : ℕ => ((m-d : ℕ) : ℂ) * (c / m)) atTop (𝓝 c) := by
  have hi : Tendsto (fun m : ℕ => (m : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).ofReal
  have ht := ((hi.const_mul (d : ℂ)).const_sub 1).mul_const c
  rw [mul_zero, sub_zero, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop d, eventually_gt_atTop 0] with m hm hm'
  rw [Nat.cast_sub hm]
  have h0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm'.ne'
  field_simp

variable [Fintype J]

/-- Slots still available when `d j` of the `m` slots at label `j` have been marked. -/
def slots (x : J → I) (c : J → ℂ) (d : J → ℕ) (m : ℕ) : List (Factor I) :=
  blocks x (fun j => c j / m) (fun j => m - d j) Finset.univ.toList

private theorem mem_slots {x : J → I} {c : J → ℂ} {d : J → ℕ} {m : ℕ}
    {b : Factor I} (hb : b ∈ slots x c d m) : ∃ j, b = (c j / m, true, x j) := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hb
  exact ⟨j, (List.mem_replicate.mp hj).2⟩

theorem allowed (x : J → I) (c : J → ℂ) (hc : ∀ j, 0 ≤ (c j).re) (d : J → ℕ) (m : ℕ) :
    Allowed (fun _ => True) (slots x c d m) := by
  intro b hb
  obtain ⟨j, rfl⟩ := mem_slots hb
  exact ⟨by rw [Complex.div_natCast_re]; exact div_nonneg (hc j) (Nat.cast_nonneg m), trivial⟩

private def markAt [DecidableEq J] (d : J → ℕ) (j i : J) : ℕ :=
  if i = j then d i + 1 else d i

private theorem recursion [DecidableEq J] (hs : Symmetric F) (x : J → I) (c : J → ℂ)
    (d : J → ℕ) (p n : List I) (k : ℕ) (hk : n.length = p.length + k) (m : ℕ) :
    (k : ℂ) * gen F (slots x c d m) p n =
      ∑ j, ((m - d j : ℕ) : ℂ) * (c j / m) *
        gen F (slots x c (markAt d j) m) (x j :: p) n := by
  have hd (j : J) : dropOne (fun i => m - d i) j = fun i => m - markAt d j i := by
    funext i
    simp only [dropOne, markAt]
    split <;> omega
  have he := euler hs x (fun i => c i / m) (fun i => m - d i)
    Finset.univ.toList (Finset.nodup_toList _) p n
  simpa only [Finset.toList_toFinset, hd, hk, Nat.cast_add, add_sub_cancel_left, slots] using he

theorem limit (hs : Symmetric F) (x : J → I) (c : J → ℂ) (d : J → ℕ)
    (p n : List I) (k : ℕ) (hk : n.length = p.length + k) :
    Tendsto (fun m : ℕ => gen F (slots x c d m) p n) atTop
      (𝓝 (eval F x c p n k / k.factorial)) := by
  classical
  induction k generalizing d p with
  | zero =>
    rw [eval_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    refine tendsto_const_nhds.congr fun m => (full hs _ ?_ p n (by omega)).symm
    intro b hb
    obtain ⟨j, rfl⟩ := mem_slots hb
    rfl
  | succ k ih =>
    have hi (j : J) := (weight (c j) (d j)).mul
      (ih (markAt d j) (x j :: p) (by simp only [List.length_cons]; omega))
    have h := (tendsto_finsetSum Finset.univ (fun j _ => hi j)).div_const ((k+1 : ℕ) : ℂ)
    rw [eval_succ hs, Nat.factorial_succ, Nat.cast_mul, mul_comm ((k+1 : ℕ) : ℂ),
      ← div_div, Finset.sum_div]
    simp only [mul_div_assoc]
    refine h.congr fun m => ?_
    rw [← recursion hs x c d p n _ hk m, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power
end
