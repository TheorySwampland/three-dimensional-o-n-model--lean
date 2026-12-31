module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Transit

/-! The incoming table is exactly the packed word law. Restrict the
entire private sequence to a desired site set before removing any stage. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Finset MeasureTheory Reference
open History (Stage prior)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (group combine)
open Carrier.Balance
open Meet.Reading (event measurable_event project)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A F C U : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m L₀ : ℕ} {d E : ℝ}

theorem block {q : Letters A} {p : Letters (Word A m)} (h : Trace.Packed q p)
    (hq : Trace.Strict q) (N : ℕ) :
    blockTable q hq m N = table p (h.strict hq) (box N) := by
  refine Law.ext (funext fun x => ?_)
  have hm : Measurable (Trace.cells (A := A) m) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  have he : (Trace.cells m) ⁻¹' event (box N) x =
      event (box (combine N m)) ((group A N m).symm x) := by
    ext w
    change group A N m ((box (combine N m)).restrict w) = x ↔
      (box (combine N m)).restrict w = (group A N m).symm x
    exact ((group A N m).eq_symm_apply).symm
  change entries q (box (combine N m)) ((group A N m).symm x) = entries p (box N) x
  rw [h,← Trace.cells_pack q m]
  change q.toMeasure.real _ = (q.toMeasure.map (Trace.cells m)).real (event (box N) x)
  rw [map_measureReal_apply hm (measurable_event _ _),he]
  rfl

omit [Nonempty F] in
theorem restrict {p : Letters F} (hp : Trace.Strict p) (K : F → Law U)
    {s : List (Stage (F × U))}
    (h : ∀ N, Inside s L₀ d E (box N) (tape (table p hp (box N)) K).mass)
    (V : Finset Site) : Inside s L₀ d E V (tape (table p hp V) K).mass := by
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box V).exists
  have he (W : Finset Site) : entries (Trace.pairLaw K p) W = (tape (table p hp W) K).mass :=
    funext (Trace.pair_entries K p W)
  have hd : Ports.Draws (tape (table p hp (box N)) K).mass
      (tape (table p hp V) K).mass (project hN) := by
    rw [← he,← he]
    exact Trace.entries_project _ hN
  intro a ha S i w n hw hn hl hv
  exact Growth.Private.through (Q := slots V a S) (h N a ha S i w n hw hn hl (hv.trans hN)) hd
    ⟨fun x y e j hj hj' => e j hj (hN hj'),
      fun x y e j hj _ => e j hj (hv (mem_sdiff.mp hj).1),
      fun x y e j hj hj' => e j hj (hN hj'),fun x y e j hj hj' => e j hj (hN hj')⟩

variable [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]

omit [MeasurableSingletonClass U] [MeasurableSpace U] in
theorem tail {p : Letters F} (hp : Trace.Strict p) {K : F → Law C} (J : C → Law U)
    {s : List (Stage (C × U))} {z : Letters (F × C)} {q : Letters C}
    (hl : Trace.Link K p z q) (V : Finset Site)
    (h : Inside (prior F s) L₀ d E V (tape (table p hp V) (extendBy K J)).mass) :
    Inside s L₀ d E V (tape (table q (hl.next_strict hp) V) J).mass := by
  have he : table q (hl.next_strict hp) V = (table p hp V).bind (batch K) := by
    refine Law.ext (funext fun x => ?_)
    exact congrFun (congrFun hl.output V) x
  rw [he]
  intro a ha S i w n hw hn h₀ hv
  have hh : Deep (tape (table p hp V) (extendBy K J)).mass
      (slots V (a.pull (Prod.snd : F × C × U → C × U)) S) i w n (Joining.Projection.costAt d E n) :=
    h (a.pull Prod.snd) (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))
      S i w n hw hn h₀ hv
  let π : Trace.Pattern (F × C × U) V → Trace.Pattern (C × U) V := fun x => Prod.snd ∘ x
  have hd : Ports.Draws (tape (table p hp V) (extendBy K J)).mass
      (tape ((table p hp V).bind (batch K)) J).mass π :=
    fun g => (tail_image (table p hp V) K J).mean g
  intro B Y Z _ f b g ht
  rw [← hd.cost]
  exact hh _ _ _ ⟨fun x y e => ht.center _ _ fun j hj h => congrArg Prod.snd (e j hj h),
    fun x y e => ht.visible _ _ e,
    fun x y e r => ht.short _ _ (fun j hj h => congrArg Prod.snd (e j hj h)) r,
    fun x y e r => ht.long _ _ e (fun j hj h => congrArg Prod.snd (r j hj h))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
