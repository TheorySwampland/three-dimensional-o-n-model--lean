module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Mass

/-! Finite linear combinations in the labelled orientation expansion.
The weight of each ordered list of bonds is nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E} {J : E → ℝ}
  {F G : List (I × I) → ℝ} {s t : ℝ}

theorem Mass.zero (g : Graph I E) (J : E → ℝ) : Mass g J (fun _ => 0) 0 := by
  have he (n : ℕ) (l : List (I × I)) : layer g J (fun _ => 0) n l = 0 := by
    induction n generalizing l with
    | zero => rfl
    | succ n ih => simp [layer,ih]
  unfold Mass
  simp [he]

theorem Mass.sub (hf : Mass g J F s) (hg : Mass g J G t) :
    Mass g J (fun l => F l - G l) (s - t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem Mass.nonneg (hf : Mass g J F s) (hJ : ∀ e, 0 ≤ J e) (h : ∀ l, 0 ≤ F l) :
    0 ≤ s :=
  (Mass.zero g J).mono hf hJ h

theorem Mass.unique (hf : Mass g J F s) (hg : Mass g J F t) : s = t :=
  HasSum.unique hf hg

theorem Mass.sum {α : Type*} (s : Finset α) {F : α → List (I × I) → ℝ} {z : α → ℝ}
    (hf : ∀ a ∈ s, Mass g J (F a) (z a)) :
    Mass g J (fun l => ∑ a ∈ s, F a l) (∑ a ∈ s, z a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Mass.zero g J
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch
end
