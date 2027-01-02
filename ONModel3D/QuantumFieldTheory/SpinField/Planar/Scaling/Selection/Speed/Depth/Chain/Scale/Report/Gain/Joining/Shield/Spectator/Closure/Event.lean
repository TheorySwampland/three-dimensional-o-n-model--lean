module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Action
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! Characteristic multipliers form a sigma algebra. This promotes their pointwise identities to all bounded measurable observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure

open Filter MeasureTheory Network
open scoped Classical Topology

variable {Ω : Type}

namespace Tests

variable (P : Tests Ω)

def Admits (s : Set Ω) := s.indicator (fun _ => (1:ℝ)) ∈ P.action

theorem admits_empty : P.Admits ∅ := by
  unfold Admits
  rw [Set.indicator_empty]
  exact P.action.zero_mem

variable {P} {s t : Set Ω}

theorem Admits.compl (hs : P.Admits s) : P.Admits sᶜ := by
  have he : sᶜ.indicator (fun _ => (1:ℝ)) = 1 - s.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  unfold Admits
  rw [he]
  exact P.action.sub_mem P.action.one_mem hs

theorem Admits.inter (hs : P.Admits s) (ht : P.Admits t) : P.Admits (s ∩ t) := by
  have he : (s ∩ t).indicator (fun _ => (1:ℝ)) =
      s.indicator (fun _ => (1:ℝ)) * t.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [hx,hy]
  unfold Admits
  rw [he]
  exact P.action.mul_mem hs ht

theorem Admits.union (hs : P.Admits s) (ht : P.Admits t) : P.Admits (s ∪ t) := by
  simpa only [Set.compl_inter,compl_compl] using (hs.compl.inter ht.compl).compl

variable (P)

theorem admits_union (s : ℕ → Set Ω) (hs : ∀ i, P.Admits (s i)) :
    P.Admits (⋃ i, s i) := by
  let a := fun n => ⋃ i ∈ Finset.range n, s i
  have ha (n) : P.Admits (a n) := by
    induction n with
    | zero => simpa [a] using P.admits_empty
    | succ n ih =>
      rw [show a (n+1) = s n ∪ a n by simp only [a,Finset.range_add_one,Finset.set_biUnion_insert]]
      exact (hs n).union ih
  refine P.action_stable (fun n => (a n).indicator (fun _ => 1)) _ 1 ha ?_ ?_
  · intro n x
    by_cases hx : x ∈ a n <;> simp [hx]
  intro x
  refine tendsto_const_nhds.congr' ?_
  by_cases hx : x ∈ ⋃ i, s i
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    filter_upwards [eventually_gt_atTop i] with n hn
    have hn' : x ∈ a n := Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hn,hi⟩
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hn']
  exact .of_forall fun n => by
    have hn : x ∉ a n := by
      intro h
      obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp h
      exact hx (Set.mem_iUnion.mpr ⟨i,hi⟩)
    simp only [Set.indicator_of_notMem hx,Set.indicator_of_notMem hn]

@[instance_reducible] def events : MeasurableSpace Ω where
  MeasurableSet' := P.Admits
  measurableSet_empty := P.admits_empty
  measurableSet_compl _ h := h.compl
  measurableSet_iUnion := P.admits_union

theorem contains (h₁ : (1 : Ω → ℝ) ∈ P.space) {f : Ω → ℝ} (hf : Measurable[P.events] f)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) : f ∈ P.space := by
  let _ := P.events
  have hs (s : Set Ω) (h : MeasurableSet s) : s.indicator (fun _ => (1:ℝ)) ∈ P.space := by
    rw [← mul_one (s.indicator _)]
    exact P.act h h₁
  have hh (g : SimpleFunc Ω ℝ) : (fun x => g x) ∈ P.space := by
    induction g using SimpleFunc.induction with
    | @const c s h =>
      convert P.space.smul_mem c (hs s h) using 1
      funext x
      by_cases hx : x ∈ s <;> simp [SimpleFunc.piecewise_apply,hx]
    | @add u v _ hu hv => exact P.space.add_mem hu hv
  let B := {t : ℝ | |t| ≤ C}
  have h₀ : 0 ∈ B := (abs_zero (α := ℝ)).le.trans hc
  let a := SimpleFunc.approxOn f hf B 0 h₀
  exact P.stable (fun n x => a n x) f C (fun n => hh _)
    (fun n x => SimpleFunc.approxOn_mem hf h₀ n x)
    (fun x => SimpleFunc.tendsto_approxOn hf h₀ (subset_closure (hb x)))

end Tests

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure
end
