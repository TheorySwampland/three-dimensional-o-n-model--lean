module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Active

/-! Closure of the quadratic signature test under arbitrary nonnegative mixed
directional derivatives. The perturbation is simultaneous in all directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Filter
open scoped Topology

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {w : Poly ι} {d : ℕ} {l : List (ι → ℝ)}

def mix (l : List (ι → ℝ)) (w : Poly ι) : Poly ι := l.foldr diff w

@[simp] theorem mix_nil (w : Poly ι) : mix [] w = w := rfl

@[simp] theorem mix_cons (a : ι → ℝ) (l : List (ι → ℝ)) (w : Poly ι) :
    mix (a :: l) w = diff a (mix l w) := rfl

theorem mix_append (l r : List (ι → ℝ)) (w : Poly ι) :
    mix (l ++ r) w = mix l (mix r w) := by simp [mix]

theorem mix_diff (l : List (ι → ℝ)) (a : ι → ℝ) (w : Poly ι) :
    mix l (diff a w) = diff a (mix l w) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [mix_cons,ih,diff_comm,mix_cons]

theorem mix_nonneg (hw : 0 ≤ w) (hl : ∀ a ∈ l, 0 ≤ a) : 0 ≤ mix l w := by
  induction l with
  | nil => exact hw
  | cons a l ih =>
    simp only [List.forall_mem_cons] at hl
    exact diff_nonneg (ih hl.2) hl.1

theorem Degree.mix_of_add (hd : Degree (l.length + d) w) : Degree d (mix l w) := by
  induction l generalizing d with
  | nil => simpa using hd
  | cons a l ih =>
    rw [List.length_cons,show l.length + 1 + d = l.length + (d+1) by omega] at hd
    exact (ih hd).diff_of_succ a

theorem Regular.mix_pos (hw : Regular (l.length + d) w) (hl : ∀ a ∈ l, ∀ i, 0 < a i) :
    Regular d (mix l w) := by
  induction l generalizing d with
  | nil => simpa using hw
  | cons a l ih =>
    rw [List.length_cons,show l.length + 1 + d = l.length + (d+1) by omega] at hw
    simp only [List.forall_mem_cons] at hl
    exact (ih hw hl.2).diff_pos hl.1

theorem continuous_shift (l : List (ι → ℝ)) (w : Poly ι) (s : Finset ι) :
    Continuous (fun t : ℝ => mix (l.map (fun a i => a i + t)) w s) := by
  induction l generalizing s with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [List.map_cons,mix_cons,diff]
    refine continuous_finsetSum _ fun i _ => (continuous_const.add continuous_id).mul ?_
    by_cases hi : i ∈ s
    · simpa [part,hi] using (continuous_const (y := (0 : ℝ)) (X := ℝ))
    · simpa [part,hi] using ih (insert i s)

theorem Regular.mixed (hw : Regular (l.length + 2) w) (hl : ∀ a ∈ l, 0 ≤ a) :
    OnePositive (hess (mix l w)) := by
  let M := fun t : ℝ => hess (mix (l.map (fun a i => a i + t)) w)
  have hm : Continuous M := by
    apply continuous_matrix
    intro i j
    by_cases h : i = j
    · simp only [M,h,hess_diag]
      exact continuous_const
    · simpa only [M,hess_apply _ h] using continuous_shift l w {i,j}
  have h0 : M 0 = hess (mix l w) := by simp [M]
  rw [← h0]
  apply onePositive_of_tendsto ((hm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply Regular.hessian
  apply Regular.mix_pos
  · simpa using hw
  · intro a ha i
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact add_pos_of_nonneg_of_pos (hl _ hb i) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
