module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! A linear class of bounded Borel tests closed under bounded
pointwise convergence is determined by a generating intersection
system. This is used for parameter measurability and for products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N

open Filter MeasureTheory Network
open scoped Topology

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]

open scoped Function

def test {s : Set Ω} (hs : MeasurableSet s) : Table.Map Ω :=
  Table.ofBound (s.indicator (fun _ => 1)) (measurable_const.indicator hs) 1 fun x => by
    by_cases hx : x ∈ s <;> simp [hx]

theorem test_apply {s : Set Ω} (hs : MeasurableSet s) (x : Ω) :
    test hs x = s.indicator (fun _ => 1) x := rfl

theorem test_le {s : Set Ω} (hs : MeasurableSet s) : ‖test hs‖ ≤ 1 := by
  refine (Table.norm_le zero_le_one).mpr fun x => ?_
  by_cases hx : x ∈ s <;> simp [test_apply,hx]

def Stable (P : Submodule ℝ (Table.Map Ω)) : Prop :=
  ∀ (f : ℕ → Table.Map Ω) (g : Table.Map Ω) (C : ℝ), (∀ n, f n ∈ P) →
    (∀ n, ‖f n‖ ≤ C) → (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → g ∈ P

variable (P : Submodule ℝ (Table.Map Ω))

private theorem simple (h : ∀ s (hs : MeasurableSet s), test hs ∈ P) (g : SimpleFunc Ω ℝ) :
    ∃ f ∈ P, ∀ x, f x = g x := by
  induction g using SimpleFunc.induction with
  | @const c s hs =>
    refine ⟨c • test hs,P.smul_mem c (h _ hs),fun x => ?_⟩
    change c * test hs x = _
    by_cases hx : x ∈ s <;> simp [test_apply,SimpleFunc.piecewise_apply,hx]
  | @add u v _ hu hv =>
    obtain ⟨f,hf,he⟩ := hu
    obtain ⟨g,hg,hg'⟩ := hv
    refine ⟨f+g,P.add_mem hf hg,fun x => ?_⟩
    exact congrArg₂ (· + ·) (he x) (hg' x)

private theorem all_tests (hP : Stable P)
    (h : ∀ s (hs : MeasurableSet s), test hs ∈ P) (f : Table.Map Ω) : f ∈ P := by
  let B : Set ℝ := {t | ‖t‖ ≤ ‖f‖}
  have h₀ : (0:ℝ) ∈ B := by simp [B]
  let a := SimpleFunc.approxOn f (Table.measurable f) B 0 h₀
  choose g hg he using fun n => simple P h (a n)
  refine hP g f ‖f‖ hg ?_ ?_
  · intro n
    refine (Table.norm_le (norm_nonneg _)).mpr fun x => ?_
    rw [he]
    exact SimpleFunc.approxOn_mem (Table.measurable f) h₀ n x
  intro x
  simp_rw [he]
  exact SimpleFunc.tendsto_approxOn (Table.measurable f) h₀
    (subset_closure (Table.norm_eval_le f x))

private theorem union (hP : Stable P) (D : ℕ → Set Ω) (hd : Pairwise (Disjoint on D))
    (hD : ∀ n, MeasurableSet (D n)) (h : ∀ n, test (hD n) ∈ P) :
    test (MeasurableSet.iUnion hD) ∈ P := by
  let B (n : ℕ) := ⋃ j ∈ Finset.range n, D j
  have hB (n) : MeasurableSet (B n) := MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => hD j
  refine hP (fun n => test (hB n)) _ 1 ?_ (fun _ => test_le _) ?_
  · intro n
    have he : test (hB n) = ∑ j ∈ Finset.range n, test (hD j) := by
      apply Table.ext
      intro x
      change test (hB n) x = Table.eval x (∑ j ∈ Finset.range n, test (hD j))
      rw [map_sum]
      by_cases hx : x ∈ B n
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hj,hj'⟩ := Set.mem_iUnion.mp hj
        rw [Finset.sum_eq_single_of_mem j hj]
        · simp [test_apply,hx,hj']
        intro k _ hk
        have hn : x ∉ D k := Set.disjoint_left.mp (hd hk.symm) hj'
        simp [test_apply,hn]
      rw [test_apply,Set.indicator_of_notMem hx]
      refine (Finset.sum_eq_zero fun j hj => ?_).symm
      have hn : x ∉ D j := fun h => hx (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩)
      simp [test_apply,hn]
    rw [he]
    exact P.sum_mem fun j _ => h j
  intro x
  refine tendsto_const_nhds.congr' ?_
  by_cases hx : x ∈ ⋃ j, D j
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    filter_upwards [eventually_gt_atTop j] with n hn
    have hm : x ∈ B n := Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hn,hj⟩⟩
    simp [test_apply,hx,hm]
  filter_upwards with n
  have hn : x ∉ B n := by
    intro h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    obtain ⟨_,hj⟩ := Set.mem_iUnion.mp hj
    exact hx (Set.mem_iUnion.mpr ⟨j,hj⟩)
  simp [test_apply,hx,hn]

theorem determine {S : Set (Set Ω)} (hP : Stable P)
    (hgen : ‹MeasurableSpace Ω› = MeasurableSpace.generateFrom S) (hS : IsPiSystem S)
    (hu : test (MeasurableSet.univ (α := Ω)) ∈ P)
    (hs : ∀ s ∈ S, ∀ h : MeasurableSet s, test h ∈ P) (f : Table.Map Ω) : f ∈ P := by
  apply all_tests P hP _ f
  intro D hD
  induction D, hD using MeasurableSpace.induction_on_inter hgen hS with
  | empty =>
    have he : test (MeasurableSet.empty (α := Ω)) = 0 := Table.ext fun x => by
      rw [test_apply,Set.indicator_of_notMem (Set.notMem_empty _)]
      rfl
    rw [he]
    exact P.zero_mem
  | basic D hD => exact hs _ hD _
  | compl D hD ih =>
    have he : test hD.compl = test MeasurableSet.univ - test hD := by
      apply Table.ext
      intro x
      change test hD.compl x = test MeasurableSet.univ x - test hD x
      by_cases hx : x ∈ D <;> simp [test_apply,hx]
    rw [he]
    exact P.sub_mem hu ih
  | iUnion D hd hD ih => exact union P hP D hd hD ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N
end
