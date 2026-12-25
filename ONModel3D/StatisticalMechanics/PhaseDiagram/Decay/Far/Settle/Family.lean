module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Bound

/-! The bound of reconnect/trace.md (2) for multisets of legs, each negative leg with its
own size, and the homogeneity of the seminorm in the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle

open Finset MeasureTheory
open Duration (Window windowed two)
open Ratio.Far (level level_eq)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem exists_family {α : Type*} {n : ℕ} {S : Multiset α} (h : S.card = n) :
    ∃ a : Fin n → α, univ.val.map a = S := by
  have e := S.coe_toList
  generalize S.toList = l at e
  subst e
  rw [Multiset.coe_card] at h
  subst h
  exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩

/-- Legs with their sizes. -/
theorem table_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {n : ℕ} {P : Multiset Window}
    {M : Multiset (Window × ℝ)} (hP : P.card = n) (hM : M.card = n) (h0 : ∀ f ∈ P, 0 ≤ f)
    (hb : ∀ x ∈ M, 0 < x.2) (hl : ∀ S ≤ P, ∀ x ∈ M, level i j ν S.sum x.1 ≤ x.2 ^ 2) :
    |windowed i j ν P (M.map Prod.fst)| ≤ 2 ^ n * (cost n * (M.map Prod.snd).prod) := by
  obtain ⟨p, rfl⟩ := exists_family hP
  obtain ⟨a, rfl⟩ := exists_family hM
  have hm (k : Fin n) : a k ∈ univ.val.map a := Multiset.mem_map_of_mem a (mem_univ k)
  have h1 := family_le h hij (P := p) (fun k => h0 _ (Multiset.mem_map_of_mem p (mem_univ k)))
    (fun k => (a k).1) (b := fun k => (a k).2) (fun k => hb _ (hm k)) fun S k =>
      hl (S.val.map p) (Multiset.map_le_map (val_le_iff.mpr (subset_univ S))) _ (hm k)
  rw [Fintype.card_fin] at h1
  rw [Multiset.map_map, Multiset.map_map]
  exact h1

theorem two_source (p f : Window) (c : ℝ) : two i j ν (c • p) f = c * two i j ν p f := by
  have h := Duration.windowed_smul (i := i) (j := j) (ν := ν) {f} 0 c {p}
  rw [Multiset.map_singleton, add_zero, add_zero, Multiset.card_singleton, pow_one,
    windowed_swap, windowed_swap {f}] at h
  exact h

theorem level_source (p f : Window) (c : ℝ) : level i j ν (c • p) f = c ^ 2 * level i j ν p f := by
  have h := Duration.windowed_smul (i := i) (j := j) (ν := ν) {f, f} 0 c {p, p}
  have e : ({p, p} : Multiset Window).map (c • ·) = {c • p, c • p} := by simp
  rw [e, add_zero, add_zero, Multiset.card_pair, windowed_swap, windowed_swap {f, f}] at h
  rw [level_eq, level_eq, h, two_source]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle
end
