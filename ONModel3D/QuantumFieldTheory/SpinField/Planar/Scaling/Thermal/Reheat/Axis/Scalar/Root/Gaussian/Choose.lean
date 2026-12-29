module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh
import Mathlib.Data.Finset.Max

/-! A single admissible cutoff tends to infinity along the fine mesh
whenever each sufficiently large fixed cutoff works eventually. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter

noncomputable def choose (a : Spacing) (P : ℕ → Prop) : ℕ := by
  classical
  let S := (Finset.range (meshRadius a + 1)).filter P
  exact if h : S.Nonempty then S.max' h else 0

theorem choose_spec {a : Spacing} {P : ℕ → Prop} {j : ℕ}
    (hj : j ≤ meshRadius a) (hP : P j) :
    j ≤ choose a P ∧ choose a P ≤ meshRadius a ∧ P (choose a P) := by
  classical
  let S := (Finset.range (meshRadius a + 1)).filter P
  have hj' : j ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),hP⟩
  have hs : S.Nonempty := ⟨j,hj'⟩
  have hchoose : choose a P = S.max' hs := by
    unfold choose
    exact dite_eq_left hs
  rw [hchoose]
  have hm := Finset.mem_filter.mp (Finset.max'_mem S hs)
  exact ⟨Finset.le_max' S j hj',Nat.le_of_lt_succ (Finset.mem_range.mp hm.1),hm.2⟩

theorem choose_good {a : ℕ → Spacing} (ha : Vanishing a) {P : ℕ → ℕ → Prop}
    (hP : ∀ᶠ j in atTop, ∀ᶠ k in atTop, P k j) :
    (∀ᶠ k in atTop, P k (choose (a k) (P k))) ∧
      Tendsto (fun k => choose (a k) (P k)) atTop atTop := by
  have ht (M : ℕ) : ∀ᶠ k in atTop, M ≤ choose (a k) (P k) ∧ P k (choose (a k) (P k)) := by
    obtain ⟨j,hj,hrow⟩ := ((eventually_ge_atTop M).and hP).exists
    filter_upwards [hrow,(meshRadius_tendsto ha).eventually_ge_atTop j] with k hk hsize
    obtain ⟨hl,_,hp⟩ := choose_spec hsize hk
    exact ⟨hj.trans hl,hp⟩
  exact ⟨(ht 0).mono fun _ hk => hk.2,tendsto_atTop.mpr fun M => (ht M).mono fun _ hk => hk.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
