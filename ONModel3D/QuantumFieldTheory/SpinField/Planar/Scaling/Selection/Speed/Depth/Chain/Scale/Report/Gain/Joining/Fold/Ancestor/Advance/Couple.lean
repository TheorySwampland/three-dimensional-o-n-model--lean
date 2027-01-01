module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Weighted

/-! Use a single interpolation variable for the posterior and its signed output law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Update.Power (Pair)
open Reverse (Test)
open Marginal

variable {A : Type} [Fintype A] {s d n : ℕ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine le_combine)
open Meet.Taylor (kernel table response)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Marginal (energySeries energy_zero)
open Marginal.Grade (ray)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {p q : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x)

def stage (v : Pair A s) (f : Test A s) (z : Word A s) : Direction :=
  response ((table p hp (box (combine s m))).posterior (kernel (Meet.Terminal.support hc s)) z)
    (Chain.Scale.Report.Gain.Carrier.energy v.1 (combine s m))
    (fun x => f (Recovery.Layer.Band.Tree.extract (le_combine s m) x))

def coupled (v : Pair A s) (f : Test A s) : Direction :=
  ∑ z, (C (Update.average hq s (Pi.single z 1)) + ray (v.2 (Pi.single z 1))) *
    stage hc hp v f z

set_option maxHeartbeats 650000 in
theorem patch (y : ℕ → Pair A s) (f : Test A s) (n : ℕ) :
    Grade.linked n (weighted (Update.average hq s) (fun j => (y j).2)
      (Posterior.projection hc hp y (le_refl s) (fun x => C (f x))),
      fun t => coupled hc hp hq (Jet.curve y n t) f) := by
  let u (z : Word A s) : Grade.Pair :=
    (value (Update.average hq s) (fun j => (y j).2) z,fun t =>
      C (Update.average hq s (Pi.single z 1)) + ray ((Jet.curve y n t).2 (Pi.single z 1)))
  let v (z : Word A s) : Grade.Pair :=
    (Posterior.projection hc hp y (le_refl s) (fun x => C (f x)) z,
      fun t => stage hc hp (Jet.curve y n t) f z)
  have hv (z) : Grade.linked n (v z) := by
    have h := Grade.response_link
      ((table p hp (box (combine s m))).posterior (kernel (Meet.Terminal.support hc s)) z)
      (energy_zero (fun j => (y j).1) (combine s m))
      (fun x => f (Recovery.Layer.Band.Tree.extract (le_combine s m) x)) n
    simp_rw [Cell.path_eq] at h
    exact h
  have he : Grade.linked n (∑ z, u z * v z) :=
    Grade.linked.sum fun z _ => (entry_link y (Update.average hq s) z n).mul (hv z)
  convert he using 1
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  funext t
  rw [Prod.snd_sum,Finset.sum_apply]
  rfl

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
