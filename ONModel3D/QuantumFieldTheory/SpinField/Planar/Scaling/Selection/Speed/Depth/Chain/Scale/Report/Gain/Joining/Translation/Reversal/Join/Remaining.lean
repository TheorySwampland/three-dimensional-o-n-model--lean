module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Closed

/-! The frozen action for an arbitrary subset uses only the unseen letters. Pointwise matching extends to the actual normal measures without changing the priced test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Mark.Tree (nodes nodes_join)
open Acceleration.Support (Fiber Carrier Space point)
open Acceleration.Start.Local (region site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V Y : Finset Site}
    {a χ : Wide} {l : List ↥V} {i j : ↥V}
    (p : ∀ i : ↥V, Fiber F v r {i.val})
    (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hV : V ⊆ X) {x : Fiber F u r X} (hd : Disjoint Y (named l))
    (hy : Y ⊆ X) (hw : Carrier F u r Y x.val)

set_option maxHeartbeats 900000
open Translation.Reversal.Monomial
  (Frozen frozen frozen_value frozenOrder frozen_on frozenPrice unassigned unfilled rest rest_tested
   rest_nodes place_free join join_carrier)

variable {J : Finset ↥V} (hn : l.Nodup) (hl : ∀ i : ↥V, i ∈ l ↔ i ∉ J)
    (hd' : Disjoint (unassigned V J) Y)
    {f : Table.Map (Fiber F u r X)} (hf : Symmetric a (fixed f))
    (T₀ : Table.Map (Frozen F v r (unassigned V J)))
    (hT : ∀ y : Frozen F v r (unassigned V J), ∀ h : Carrier F u r X (Translation.Reversal.Monomial.join x.val y),
      frozenPrice χ y * T₀ y =
        Slot.price F a.val (Translation.Reversal.Monomial.join x.val y) * f ⟨Translation.Reversal.Monomial.join x.val y,h⟩)

theorem collect_congr (a χ : Wide) (U U' : (∀ i : ↥V, Space F v r {i.val})) (he : ∀ i ∈ l, U i = U' i) :
    collect (u := u) (X := X) a χ U l = collect a χ U' l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [collect,collect,he i List.mem_cons_self,ih (fun j hj => he j (List.mem_cons_of_mem i hj))]

include hr hu hg hV hy hw hn hl hd' hf hT in
theorem collected_value (ha : a.val ≤ χ.val) (U : (∀ i : ↥V, Space F v r {i.val})) :
    Slot.price F a.val x.val * collect a χ U l f x =
      N.eval _ (frozen (unfilled J U)) T₀ := by
  let z := fun i : ↥V => Acceleration.Support.unit F v r {i.val}
  let U' : (∀ i : ↥V, Space F v r {i.val}) := fun i => if i ∈ J then point χ (z i) else U i
  have hu' : ∀ i ∉ J, U' i = U i := fun i hi => ite_eq_right hi
  have h₁ := collect_congr (u := u) (X := X) a χ U' U
    (l := l) (fun i hi => hu' i ((hl i).mp hi))
  have h₂ : unfilled J U' = unfilled J U := funext fun i => hu' _ (place_free i)
  rw [← h₁,← h₂]
  let P := fun x' : (∀ i : ↥V, Space F v r {i.val}) => Slot.price F a.val x.val * collect a χ x' l f x
  let Q := fun x' : (∀ i : ↥V, Space F v r {i.val}) => N.eval _ (frozen (unfilled J x')) T₀
  refine frozen_on (f := P) (g := Q) χ Jᶜ ?_ ?_ z ?_ U' ?_
  · intro y i hi
    have htest := collect_tested y a χ i ((hl i).mpr (mem_compl.mp hi)) hn (N.dirac x) f
    simp only [N.eval_dirac] at htest
    exact htest.mul _
  · intro y i hi
    exact rest_tested (x := y) T₀ i (mem_compl.mp hi)
  · exact fun p _ => collected_at p hr hu hg hV hy hw hn hl hd' hf T₀ hT ha
  intro i hi
  exact ite_eq_left (not_not.mp (mt mem_compl.mpr hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
