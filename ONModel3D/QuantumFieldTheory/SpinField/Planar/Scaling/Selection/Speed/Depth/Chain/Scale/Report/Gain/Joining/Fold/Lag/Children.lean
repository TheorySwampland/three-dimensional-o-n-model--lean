module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Step

/-! Group the individual translated observations in one measured parent cell before using the centered insertion estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Finset Reference WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside child_room)
open Actual
open Actual.Jet (Fields Laws)
open Actual.Ancestor
open Actual.Ancestor.Insert (pair before after)
open Actual.Update.Ring (combine_mono)
open Actual.Reverse (Test)
open Potential
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m n : ℕ} {K : Channel (width m) A}
    {κ : ℝ} (hκ : 0 < κ) {q : ℕ → ℕ → Letters A} (hq : ∀ s i, Lower (q s i) κ)
    {S : ℕ → ℕ} (hc : Meet.Mixing.Interior K) (F : Laws A X S) (V : Fields X q)
    (s : ℕ) (x : X) (i : ℕ)

def child (u : ℕ) (c : ↥(box m)) (z : Word A (combine u m)) : Direction :=
  Potential.Cell.value hκ hq V s x i u
    (Chain.Scale.Report.Gain.Carrier.Balance.crop (move_inside c.property (child_room m u)) z)

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem children (u : ℕ) (z : Word A (combine u m)) :
    Potential.Cell.block hκ hq V s x i m u z =
      ∑ c : ↥(box m), child hκ hq V s x i u c z := by
  ext t
  simp only [Potential.Cell.block,Potential.Cell.children_apply,Update.central,map_sum,child,
    Potential.Cell.value,coeff_mk,Potential.Center.observe_eq]

variable {u : ℕ} (hn : combine n m ≤ S s) (hu : u ≤ n) (f : Test A n)

def inCell (c : ↥(box m)) : Direction :=
  pair (Advance.panel_read hκ hq F s x i hn) (fun y => (Posterior.channel hc n y).mean f)
    (Posterior.crop (combine_mono m hu) (child hκ hq V s x i u c))

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem inCell_sum :
    ∑ c : ↥(box m), inCell hκ hq hc F V s x i hn hu f c =
      before hκ hq hc F V s x i hn hu f := by
  let g := fun c : ↥(box m) => Posterior.crop (combine_mono m hu) (child hκ hq V s x i u c)
  let G := Posterior.crop (combine_mono m hu) (Potential.Cell.block hκ hq V s x i m u)
  have e (z : Word A (combine n m)) : G z = ∑ c, C (1:ℝ) * g c z := by
    simp only [G,g,Posterior.crop,Function.comp_apply,children,map_one,one_mul]
  have h := Insert.pair_sum (fun _ : ↥(box m) => (1:ℝ))
    (Update.average (Meet.Reading.positive (hq s i) hκ) (S s)) (fun d => F s x d i)
    hn (fun y => (Posterior.channel hc n y).mean f) g G e
  simp only [map_one,one_mul] at h
  exact h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
