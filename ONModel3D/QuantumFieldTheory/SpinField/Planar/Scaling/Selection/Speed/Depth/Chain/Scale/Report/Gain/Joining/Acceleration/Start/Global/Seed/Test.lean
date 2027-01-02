module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Table

/-! An equality on all actual letter atoms extends to their joint law by replacing one slot at a time. Each one-slot functional remains a bounded measurable test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested tuple_tested)
open MeasureTheory Function Finset
open scoped Classical

variable {I E U Y : Type} [Fintype I] [MeasurableSpace E] [MeasurableSpace U]

variable (P : (I → N E) → ℝ) (Q : (I → N U) → ℝ)
    (x : I → N E) (y : I → N U) (a : I → Y → N E) (b : I → Y → N U)

theorem replace_all [DecidableEq I] (hp : ∀ z i, Tested (fun m => P (update z i m)))
    (hq : ∀ z i, Tested (fun m => Q (update z i m)))
    (h : ∀ i (L : Table.Map E) (T : Table.Map U),
      (∀ w, N.eval _ (a i w) L = N.eval _ (b i w) T) →
        N.eval _ (x i) L = N.eval _ (y i) T)
    (ha : ∀ z : I → Y, P (fun i => a i (z i)) = Q (fun i => b i (z i))) :
    P x = Q y := by
  have he (S : Finset I) : ∀ (x' : I → N E) (y' : I → N U),
      (∀ i ∈ S, x' i = x i ∧ y' i = y i) →
      (∀ i ∉ S, ∃ w, x' i = a i w ∧ y' i = b i w) → P x' = Q y' := by
    induction S using Finset.induction_on with
    | empty =>
      intro x' y' _ hs
      choose z hz using fun i => hs i (notMem_empty i)
      rw [show x' = _ from funext fun i => (hz i).1,show y' = _ from funext fun i => (hz i).2]
      exact ha z
    | @insert i S hi ih =>
      intro x' y' hc hs
      obtain ⟨L,hL⟩ := hp x' i
      obtain ⟨T,hT⟩ := hq y' i
      obtain ⟨hx,hy⟩ := hc i (mem_insert_self ..)
      have hx' : update x' i (x i) = x' := by rw [← hx,update_eq_self]
      have hy' : update y' i (y i) = y' := by rw [← hy,update_eq_self]
      refine (congrArg P hx'.symm).trans ((hL _).trans ((h i L T ?_).trans
        ((hT _).symm.trans (congrArg Q hy'))))
      intro w
      rw [← hL,← hT]
      refine ih _ _ (fun j hj => ?_) (fun j hj => ?_)
      · have hj' : j ≠ i := by rintro rfl; exact hi hj
        rw [update_of_ne hj',update_of_ne hj']
        exact hc j (mem_insert_of_mem hj)
      by_cases hj' : j = i
      · subst j
        exact ⟨w,update_self ..,update_self ..⟩
      rw [update_of_ne hj',update_of_ne hj']
      exact hs j (by simp only [mem_insert,not_or]; exact ⟨hj',hj⟩)
  exact he univ x y (fun _ _ => ⟨rfl,rfl⟩) fun i hi => (hi (mem_univ i)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
