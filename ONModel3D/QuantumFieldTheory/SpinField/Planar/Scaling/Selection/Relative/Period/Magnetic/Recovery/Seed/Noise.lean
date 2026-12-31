module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Error

/-! Summable representatives for finite combinations of local errors and modifications at bounded depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery


open Filter
open scoped Classical

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Submodule ℝ E} {x y : ℕ → E}

theorem Small.eventual (hy : Small N y) (h : ∀ᶠ n in atTop, x n - y n ∈ N) : Small N x := by
  obtain ⟨v,hv,hd⟩ := hy
  refine ⟨fun n => if x n - y n ∈ N then v n else x n,
    hv.of_norm_bounded_eventually_nat ?_,fun n => ?_⟩
  · filter_upwards [h] with n hn
    simp only [ite_eq_left hn,Real.norm_of_nonneg (norm_nonneg _),le_refl]
  · dsimp only
    split
    · rename_i hn
      simpa only [sub_add_sub_cancel] using N.add_mem hn (hd n)
    · simp

theorem Small.sum {s : Finset I} {v : I → ℕ → E}
    (h : ∀ i ∈ s, Small N (v i)) : Small N (fun n => ∑ i ∈ s, v i n) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp,fun n => ?_⟩
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Small.smul (hy : Small N y) (c : ℝ) : Small N (fun n => c • y n) :=
  hy.map (c • ContinuousLinearMap.id ℝ E) fun _ hv => N.smul_mem c hv

theorem Small.subsequence (hy : Small N y) {f : ℕ → ℕ} (hf : Function.Injective f) :
    Small N (fun n => y (f n)) := by
  obtain ⟨v,hv,hd⟩ := hy
  exact ⟨fun n => v (f n),hv.comp_injective hf,fun n => hd (f n)⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
