module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.World
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Device

/-! Each physical annular likelihood at the selected shift is
exactly the unconditioned output mass of the finite experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open MeasureTheory Finset Reference
open UniqueCFT.Report (Law)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
open Meet.Mixing.Private (observe array)
open scoped Classical

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {Ω : Type} [MeasurableSpace Ω]
    (U : Sensor Ω A) (x : Ω)

open Recovery.Layer.Band.Tree (combine iterate power outer extra extent grid child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet
open Meet.Separation (Outside)
open Selection.Return.Local.Digit.Hole (ancestor)
open Meet.Erase (rows)
variable {m g H L : ℕ} {K : Channel (width m) A} (hc : Mixing.Interior K)
    (P : Recovery.Letter.Sensor A 0 L) (σ : SpinConfiguration 2)

def leaves (u : Site) (H r : ℕ) (j : ↥(outer (H/2) H) × ↥(box r)) :=
  width r • u + child r j.1.val j.2

theorem leaves_inj (u : Site) (H r : ℕ) : Function.Injective (leaves u H r) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  let f : ↥(outer (H/2) H) → ↥(box H) := fun p => ⟨p.val,(mem_sdiff.mp p.property).1⟩
  have ht : grid H r (f i,a) = grid H r (f j,b) := Subtype.ext (add_left_cancel h)
  have he := (grid H r).injective ht
  exact Prod.ext (Subtype.ext (congrArg (fun v => v.1.val) he)) (congrArg (fun v : ↥(box H) × ↥(box r) => v.2) he)

theorem given_ring (t : ℕ) (u : Site)
    (h : ∀ a, U.read x (width (extent m t) • u + a) = P.read σ a)
    (o : Outside A (H/2) H) :
    (∫ y, (rows K (ring u H) t (fun j => y j.val)).mass ((position u H).symm o)
      ∂U.given x) =
      (Recovery.Layer.Band.Tree.panel (iterate (Terminal.rule hc) P t).output
        (outer (H/2) H) σ).mass o := by
  let r := extent m t
  let f := fun (a : ↥(outer (H/2) H)) (v : ↥(box r) → A) =>
    (power (Terminal.rule hc) t a.val v).mass (o a)
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
    ((injective_average U x (leaves u H r) (leaves_inj u H r) f).trans ?_)
  · dsimp only
    rw [ring_mass hc t y]
    refine prod_congr rfl fun i _ => ?_
    rw [rooted_shift hc]
    have he : (position u H).symm o (offset u H i) = o i :=
      congrFun ((position u H).apply_symm_apply o) i
    rw [he]
    rfl
  simp only [leaves,r,h]
  rfl

local notation "Y" => shell m g H

theorem given_panel (w : List Signal.Mark) (i : Index w)
    (h : ∀ a, U.read x (width (extent m (Y (w.get i)).1) •
      ancestor m ((Y (w.get i)).1+1) (w.get i).1 + a) = P.read σ a)
    (o : Outside A (H/2) H) :
    let t := (Y (w.get i)).1
    let u := ancestor m (t+1) (w.get i).1
    observe U (sites K Y w) (singleDraw K Y w i ((position u H).symm o)) x =
      (Recovery.Layer.Band.Tree.panel (iterate (Terminal.rule hc) P t).output
        (outer (H/2) H) σ).mass o := by
  intro t u
  rw [finite_observe]
  exact given_ring U x hc P σ t u h o

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
