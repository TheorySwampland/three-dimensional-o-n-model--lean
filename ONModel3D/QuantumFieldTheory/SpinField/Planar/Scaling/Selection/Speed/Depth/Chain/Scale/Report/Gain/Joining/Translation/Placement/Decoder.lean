module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Digit

/-! The ordinary channel and the simultaneous word retain finite continuous dependence on the original compact test record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D step)
open Stress
variable {m : ℕ} {H : Word A m → Law A} {p : Decoder Index A} {Δ : ℝ}

def bundle (Δ : ℝ) (m : ℕ) (p : Decoder Index A) : Decoder Index (Word A m) where
  law x := Law.array fun d => p.law (descend Δ m d x)
  measurable a := Finset.measurable_fun_prod _ fun d _ =>
    (p.measurable (a d)).comp (Measurable.of_eval fun _ => measurable_const.mul (measurable_pi_apply _))

def act {B : Type} [Fintype B] (H : A → Law B) (p : Decoder I A) : Decoder I B where
  law x := (p.law x).bind H
  measurable _b := Finset.measurable_fun_sum _ fun a _ =>
    (p.measurable a).mul measurable_const

def channel (Δ : ℝ) (H : Word A m → Law A) (p : Decoder Index A) :=
  act H (bundle Δ m p)

theorem Fixed.bundle (h : Fixed p) (Δ : ℝ) (m : ℕ) : Fixed (Placement.bundle Δ m p) := by
  obtain ⟨J,t,u,f,hf,he⟩ := h
  let g (x : ↥(box m) × J → ℝ) (d : ↥(box m)) := f (fun i => factor Δ m * x (d,i))
  refine ⟨↥(box m) × J,inferInstance,fun y => digit m y.1 (u y.2),
    fun x => Law.array (g x),fun a => ?_,fun x => ?_⟩
  · exact continuous_finsetProd _ fun d _ => (hf (a d)).comp
      (continuous_pi fun j => continuous_const.mul (continuous_apply (d,j)))
  exact congrArg Law.array (funext fun d => he (descend Δ m d x))

theorem Fixed.act {B : Type} [Fintype B] {p : Decoder I A}
    (h : Fixed p) (H : A → Law B) : Fixed (Placement.act H p) := by
  obtain ⟨J,t,u,f,hf,he⟩ := h
  refine ⟨J,t,u,fun x => (f x).bind H,fun b => ?_,fun x => ?_⟩
  · exact continuous_finsetSum _ fun a _ => (hf a).mul continuous_const
  exact congrArg (fun l : Law A => l.bind H) (he x)

theorem Fixed.iterate (h : Fixed p) (Δ : ℝ) (H : Word A m → Law A) (k : ℕ) :
    Fixed ((channel Δ H)^[k] p) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.bundle Δ m).act H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
