module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Elimination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Extend

/-! Each retained private row in the restart has the exact original law
given the projected earlier letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

variable {R : Layout m} {k : ℕ} {r : Rows L B} {v : Rows R B}
    {t : Balance.Track B ρ J b G} {h : Extends L R k}

local instance (priority := 2000) indexDecidable (L : Layout m) : DecidableEq L.Index :=
  fun x y => Classical.propDecidable (x = y)

structure Copies (_h : Extends L R k) (r : Rows L B) (v : Rows R B)
    (H : Word B m → Law B) : Prop where
  original : ∀ z ∈ L.leaf, v.rule k z = H
  later : ∀ i z, (i+1,z) ∈ L.nodes → v.rule (k+1+i) z = r.rule i z

namespace Copies

variable (c : Copies h r v ρ.kernel) (t : Balance.Track B ρ J b G)

include c in
theorem draw (w : R.State B U) {z : Site} (hz : (i,z) ∈ L.nodes) :
    v.draw t (k+1+i) z w = r.draw t i z (h.project b w) := by
  cases i with
  | zero =>
    have hl := (L.base z).mp hz
    change v.draw t (k+1) z w = _
    rw [Rows.draw,Rows.draw,h.input w hl,c.original z hl,History.retarget_self t]
  | succ i =>
    rw [Nat.add_succ,Rows.draw,Rows.draw,c.later i z hz,h.word w hz]

include c in
theorem refresh (η : Pattern 2 L.region) (ξ : Pattern 2 R.region)
    (z : ↥L.nodes) (f : L.State B U → ℝ) :
    (v.book t).refresh ξ (.inr (h.embed z)) (f ∘ h.project b) =
      (r.book t).refresh η (.inr z) f ∘ h.project b := by
  funext w
  change (v.draw t (k+1+z.val.1) z.val.2 w).mean
    (fun u => f (h.project b (Function.update w (.inr (h.embed z)) u))) =
    (r.draw t z.val.1 z.val.2 (h.project b w)).mean
      (fun u => f (Function.update (h.project b w) (.inr z) u))
  rw [c.draw t w z.property]
  exact congrArg _ (funext fun u => congrArg f (h.update w z u))

include c in
theorem relates (η : Pattern 2 L.region) (ξ : Pattern 2 R.region)
    (ha : ∀ f, (∀ x y, Growth.Earlier (r.book t) 1 x y → f x = f y) →
      ((v.book t).law ξ).mean (f ∘ h.project b) = ((r.book t).law η).mean f) :
    Relates (r.book t) (v.book t) η ξ (h.project b) (k+1) := by
  refine ⟨ha,?_,?_⟩
  · intro n x y he
    rintro (⟨z,d⟩|z) hz
    · have hw := Rows.word_eq (b := b) (L := R) k (x := x) (y := y)
        (fun j hj => he j (hj.trans_le (by omega)))
      exact congrFun (congrFun hw z.val) d
    change z.val.1+1 < n+1 at hz
    exact he (.inr (h.embed z)) (by change k+1+z.val.1+1 < k+1+n+1; omega)
  rintro (j|z) hj
  · exact (lt_irrefl 0 hj).elim
  exact ⟨.inr (h.embed z),rfl,c.refresh t η ξ z⟩

end Copies

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
