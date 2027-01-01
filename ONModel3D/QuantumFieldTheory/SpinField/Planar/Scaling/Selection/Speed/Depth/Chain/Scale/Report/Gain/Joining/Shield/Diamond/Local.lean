module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Refine

/-! Transport a physical insertion through its actual point refinement and the subsequent entire sequence of openings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond

open Network Network.Flow Network.Flow.Room Finset
open QFTInfra.Foundation (radius)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open scoped Classical

variable {κ : Type} {F : Frame κ} {X : Finset Site} {u r A B : ℝ}
    {q s t : Flow.Sphere} {i j x : Item} {k l m n : ℕ}
    {w v : Flow.Family}
variable {g h : Gate F q}
variable {T : Tuning κ} {K : ℝ}
open Transfer (Values openValue)
variable {W V : Values} {d : Transfer.Vector F} {D : Transfer.Dual F}
variable {U : Finset Site} {z : Flow.Family} {P : Values} {c : ℝ}

open Passage (SiteInput)
open Transfer (localValue)

theorem Linked.localValue_eq (L : Linked F u r X U v c V P) (hs : Contact.Setup F T u)
    (hv : Remote F u r X v) (h : X ⊆ U)
    (hW : Natural F u r U W) (hP : Natural F u r U P)
    (d : Transfer.Vector F) (D : Transfer.Dual F) (A : Table.Map ℕ)
    (R : SiteInput F T K u r X w q) (S : SiteInput F T K u r U z q)
    (he : nodes z = nodes w ∪ nodes v) :
    localValue F T W P d D A z q = c * localValue F T W V d D A w q := by
  have ht := touched_added hs.fit hv R.registered.2 he R.registered.1.1 S.registered.1.1
  rw [localValue,localValue]
  by_cases hw : F.touched (tag (w,q)) = 0
  · have hz := ht.trans hw
    rw [ite_eq_left hz,ite_eq_left hw]
    exact L.opened hs hv h hW hP d D (ready hs (R.untouched hw) R.sound.power)
      (ready hs (S.untouched hz) S.sound.power) he
  have hz : F.touched (tag (z,q)) ≠ 0 := fun hz => hw (ht.symm.trans hz)
  rw [ite_eq_right hz,ite_eq_right hw,ht,L.opened hs hv h hW hP d D
    (ready hs (R.changed hs.fit hw) R.sound.power) (ready hs (S.changed hs.fit hz) S.sound.power)
    (yielded_added hs.fit hv R.registered.2 he T.finer),mul_left_comm c,
    mul_left_comm c]

theorem linked_empty (he : ∀ w z, Carrier F u r X w → Carrier F u r X z →
    nodes z = nodes w → P z = V w) :
    Linked F u r X X ⟨0,Fin.elim0⟩ 1 V P := by
  intro w z hw hz h
  rw [one_mul]
  exact he w z hw hz (by simpa only [nodes,Finset.univ_eq_empty,Finset.image_empty,
    union_empty] using! h)

theorem localValue_same (hs : Contact.Setup F T u) (hW : Natural F u r X W)
    (hP : Natural F u r X P)
    (ht : ∀ w z, Carrier F u r X w → Carrier F u r X z → nodes z = nodes w → P z = V w)
    (d : Transfer.Vector F) (D : Transfer.Dual F) (A : Table.Map ℕ)
    (R : SiteInput F T K u r X w q) (S : SiteInput F T K u r X z q)
    (he : nodes z = nodes w) :
    localValue F T W P d D A z q = localValue F T W V d D A w q := by
  have hu : nodes ⟨0,Fin.elim0⟩ = ∅ := by
    change (univ : Finset (Fin 0)).image Fin.elim0 = _
    rw [univ_eq_empty,image_empty]
  have hr : Remote F u r X ⟨0,Fin.elim0⟩ := by
    intro x _ j hj
    rw [hu] at hj
    exact False.elim (notMem_empty j hj)
  have h₀ := (linked_empty ht).localValue_eq hs hr (Subset.refl X) hW hP d D A R S
    (by rw [hu,union_empty,he])
  rwa [one_mul] at h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
