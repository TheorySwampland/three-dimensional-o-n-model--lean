module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor

/-! Group the independent private inputs of each block before
updating the output alphabet. The same calculation gives the law
of every true report when starting with independent site laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Meet
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band (Tree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} (hc : Mixing.Interior K)

def drawOne (K : Channel (width m) A) (x : Site → A) (i : Site) :=
  K.rule (fun j => x (width m • i + j.val))

theorem independent (p : Site → Law A) (i : Site) :
    Tree.push (Terminal.rule hc) p i =
      (Law.array fun j : ↥K.cell => p (width m • i + j.val)).bind K.rule :=
  Letter.Packet.Sensor.restrict (fun d => p (Tree.child m i d)) (Terminal.cell hc)
    (fun _ _ he => Subtype.ext (congrArg (fun i : ↥(box m) => i.val) he)) K.rule

theorem distributed (S : Finset Site) (p : Site → Law A) :
    (Law.array fun j : ↥(K.support S) => p j.val).bind (K.block S) =
      Law.array fun i : ↥S => Tree.push (Terminal.rule hc) p i.val := by
  simp only [independent]
  rw [← Law.array_bind _ (fun _ => K.rule)]
  ext a
  simp only [Law.bind_mass,Law.mean]
  refine Fintype.sum_equiv (Letter.Packet.Sensor.group hc S) _ _ fun w => ?_
  rw [Letter.Packet.Sensor.grouped hc S p w]
  rfl

theorem iterated (S : Finset Site) (p : Site → Law A) (t : ℕ) :
    (Law.array fun j : ↥(inputs K S t) => p j.val).bind (rows K S t) =
      Law.array fun i : ↥S => (Tree.push (Terminal.rule hc))^[t+1] p i.val := by
  induction t generalizing p with
  | zero => exact distributed hc S p
  | succ t ih =>
    change (Law.array fun j : ↥(K.support (inputs K S t)) => p j.val).bind
      (fun x => (K.block (inputs K S t) x).bind (rows K S t)) = _
    rw [← Law.bind_assoc]
    rw [distributed hc,ih,Function.iterate_succ_apply _ (t+1)]

theorem report_law (S : Finset Site) (x : Site → A) (t : ℕ) :
    rows K S t (fun j => x j.val) = Law.array fun i : ↥S =>
      (Tree.push (Terminal.rule hc))^[t] (drawOne K x) i.val := by
  cases t with
  | zero => rfl
  | succ t => exact iterated hc S (drawOne K x) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
