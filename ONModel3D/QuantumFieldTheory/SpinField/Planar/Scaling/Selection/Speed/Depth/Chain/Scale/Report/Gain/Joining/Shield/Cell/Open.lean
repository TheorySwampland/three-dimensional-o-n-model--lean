module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Finish

/-! The old diagram and the insertion center can use different certificates of separation. This covers insertion near the edge of a fresh site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer.Bulk (Size)
open Acceleration.Start.Local (site region cap tone)
open Trace.Component (Remote)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r v b K : ℝ} {X U : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family} {y : Space}
open Network.Flow.Room (of_fit tag)
open Trace.Component.Diamond (Gate Ready Natural)
open Transfer (openValue Values)
variable {q : Flow.Sphere} {n : ℕ} {W V : Values} {s : ℝ}
    {o' : Flow.Family}
open Trace.Component.Diamond (order selected drop_added inside_same outside_added)
open Passage (SiteInput)
open Transfer (localValue)

set_option maxHeartbeats 650000 in
theorem Away.opened (h : Away F q p) (hs : Contact.Setup F T u)
    (hp : Carrier F u r U p) (hv : Trace.Component.Remote F s r X p)
    (hW : Natural F u r U W) (hV : Natural F u r U V)
    (d : Transfer.Vector F) (D : Transfer.Dual F)
    (R : Ready F u r U q n w) (S : Ready F u r U q n z)
    (hw : Carrier F s r X w) (he : nodes z = nodes w ∪ nodes p) :
    openValue F W d D n V z q = openValue F W d D n (Cell.attach F p V) w q := by
  induction n generalizing w z with
  | zero => exact finish hs hp hV W d D R S he (hv.disjoint hs.fit hw) (R.zero hs) (S.zero hs)
  | succ n ih =>
    by_cases hb : tag (w,q) ∈ F.blocked
    · obtain ⟨g,hg,hg'⟩ := selected hb
      have hz : g.item ∈ nodes z := he.symm ▸ mem_union_left _ hg
      obtain ⟨h₁,h₂⟩ := order hs hW d D q n
      rw [h₂ V hV _ S g hz,Gate.raw hg hg' W (Cell.attach F p V) d D n,
        Gate.expand,Gate.expand]
      refine sum_congr rfl fun b _ => ?_
      have R' := R.follow hs hg b
      have S' := S.follow hs hz b
      cases b with
      | none =>
        have E := drop_added hs.fit hv hw S.buffer.legal he hg
        obtain ⟨_,hc,_⟩ := Gate.cut hs.fit hw.1 hg
        have H : Carrier F s r X (g.follow none w) := Passage.drop hc hs.fit hw
        rw [Gate.fee,Gate.fee,Gate.test,Gate.test,one_mul,one_mul,ih R' S' H E]
      | some a =>
        have E := inside_same hs.fit hv hw S.buffer.legal he hg a
        have H := outside_added hs.fit hv hw S.buffer.legal he hg a
        have H₀ := outside hs hw hg a
        by_cases hi : g.enters
        · have E' : nodes (g.follow (some a) w) = nodes (g.follow (some a) z) := by
            rw [Gate.follow,Gate.follow,ite_eq_left hi,ite_eq_left hi,E]
          have hf := evaluate hV (R.outside hs hg a) hp (S.outside hs hz a) H
            (hv.disjoint hs.fit H₀)
          simp only [Gate.fee,Gate.test,Gate.shelf,ite_eq_left hi,hf,h₁ W hW _ _ S' R' E'.symm]
        have H' : nodes (g.follow (some a) z) = nodes (g.follow (some a) w) ∪ nodes p := by
          rw [Gate.follow,Gate.follow,ite_eq_right hi,ite_eq_right hi,H]
        have H₁ : Carrier F s r X (g.follow (some a) w) := by
          rw [Gate.follow,ite_eq_right hi]
          exact H₀
        have hf := hW _ _ (S.inside hs hz a) (R.inside hs hg a) E
        simp only [Gate.fee,Gate.test,Gate.shelf,ite_eq_right hi,hf,ih R' S' H₁ H']
    exact finish hs hp hV W d D R S he (hv.disjoint hs.fit hw) hb (h.clear hs.fit he hb)

theorem Away.local (h : Away F q p) (hs : Contact.Setup F T u)
    (hp : Carrier F u r U p) (hv : Trace.Component.Remote F s r X p)
    (hW : Natural F u r U W) (hV : Natural F u r U V)
    (d : Transfer.Vector F) (D : Transfer.Dual F) (L : Table.Map ℕ)
    (R : SiteInput F T K u r U w q) (S : SiteInput F T K u r U z q)
    (hw : Carrier F s r X w) (he : nodes z = nodes w ∪ nodes p) :
    localValue F T W V d D L z q = localValue F T W (Cell.attach F p V) d D L w q := by
  have ht := h.count hs.fit he hw.1 S.registered.1.1
  rw [localValue,localValue]
  by_cases h₀ : F.touched (tag (w,q)) = 0
  · have hz := ht.trans h₀
    rw [ite_eq_left hz,ite_eq_left h₀]
    exact h.opened hs hp hv hW hV d D
      (Trace.Component.Diamond.ready hs (R.untouched h₀) R.sound.power)
      (Trace.Component.Diamond.ready hs (S.untouched hz) S.sound.power) hw he
  have hz : F.touched (tag (z,q)) ≠ 0 := fun hz => h₀ (ht.symm.trans hz)
  rw [ite_eq_right hz,ite_eq_right h₀,ht,h.opened hs hp hv hW hV d D
    (Trace.Component.Diamond.ready hs (R.changed hs.fit h₀) R.sound.power)
    (Trace.Component.Diamond.ready hs (S.changed hs.fit hz) S.sound.power)
    (Passage.refine_points hs.fit hw q T.finer) (h.changed hs.fit he T.finer)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
