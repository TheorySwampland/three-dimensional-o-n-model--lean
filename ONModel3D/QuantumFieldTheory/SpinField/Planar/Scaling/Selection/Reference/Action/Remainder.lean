module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Series

/-! Split the nonconstant part of a formal test into coordinate multiples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Finset MvPowerSeries

variable {ι E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

namespace Series

variable [DecidableEq ι]

def embed (x : E) : Series ι E := ofFn fun d => if d = 0 then x else 0

omit [Module ℝ E] in
theorem term_embed (x : E) (d : ι →₀ ℕ) : term d (embed x) = if d = 0 then x else 0 := rfl

omit [Module ℝ E] in
theorem initial (x : E) : term (0 : ι →₀ ℕ) (embed x) = x := by
  rw [term_embed,ite_eq_left rfl]

theorem evaluate_embed (L : E →ₗ[ℝ] ℝ) (x : E) :
    evaluate L (embed x : Series ι E) = C (L x) := by
  ext d
  rw [evaluate_coeff,term_embed,coeff_C]
  split <;> simp

theorem term_X (x : Series ι E) (d : ι →₀ ℕ) (i : ι) :
    term d ((X i : MvPowerSeries ι ℝ) • x) =
      if Finsupp.single i 1 ≤ d then term (d - Finsupp.single i 1) x else 0 := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,← evaluate_coeff,evaluate_smul,X,coeff_monomial_mul]
  split <;> simp [evaluate_coeff]

theorem term_C (x : Series ι E) (d : ι →₀ ℕ) (a : ℝ) :
    term d ((C a : MvPowerSeries ι ℝ) • x) = a • term d x := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,← evaluate_coeff,evaluate_smul,coeff_C_mul,evaluate_coeff,map_smul,smul_eq_mul,
    sub_self]

omit [DecidableEq ι] in
private theorem index {d : ι →₀ ℕ} (hd : d ≠ 0) : ∃ i, Finsupp.single i 1 ≤ d := by
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hd
  rw [Finsupp.zero_apply] at hi
  exact ⟨i,Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)⟩

private def first (d : ι →₀ ℕ) : Option ι :=
  if h : d = 0 then none else some (Classical.choose (index h))

private def tail (x : Series ι E) (i : ι) : Series ι E :=
  ofFn fun d => if first (d + Finsupp.single i 1) = some i then
    term (d + Finsupp.single i 1) x else 0

private theorem term_tail (x : Series ι E) (d : ι →₀ ℕ) (i : ι) :
    term d ((X i : MvPowerSeries ι ℝ) • tail x i) =
      if first d = some i then term d x else 0 := by
  rw [term_X]
  split
  · rename_i hi
    rw [tail,term_ofFn,tsub_add_cancel_of_le hi]
  rename_i hi
  symm
  refine ite_eq_right fun h => hi ?_
  unfold first at h
  split at h
  · contradiction
  rename_i hd
  rw [← Option.some.inj h]
  exact Classical.choose_spec (index hd)

/-- Split each nonconstant multi-index at a single occupied coordinate.
There is no nonemptiness assumption on the coordinate set. -/
theorem remainder [Fintype ι] (x : Series ι E) :
    ∃ u : ι → Series ι E, x - embed (term 0 x) =
      ∑ i, (X i : MvPowerSeries ι ℝ) • u i := by
  refine ⟨tail x,?_⟩
  apply ext
  intro d
  rw [map_sub,term_embed,map_sum]
  simp only [term_tail,first]
  by_cases hd : d = 0
  · simp [hd]
  simp [hd]

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
