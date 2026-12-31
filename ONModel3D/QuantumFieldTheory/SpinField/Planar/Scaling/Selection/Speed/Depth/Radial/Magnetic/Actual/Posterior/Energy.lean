module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Translate

/-! The canonical energy with a panel cutoff is an actual spatial
sum of the local test layers. Index zero of the exhaustion uses
the empty set, whereas the first word includes the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior

open Finset Filter MeasureTheory Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular times finite_step)
open Cylinder (inject)
open Actual.Reverse (Test lift)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Chain.Scale.Report.Gain.Carrier
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m s k n : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open Insertion (sumAt read)
open Meet.Restart.Layer (translate translate_atom contribution)

theorem energy_eq (hk : K.push q = q) (hh : Homogeneous q)
    (hq : ∀ S x, 0 < entries q S x) (n : ℕ) (f : regular hk) :
    inject hk n (energy (canon hq f.val) n) =
      sumAt hk (box (3*n/4)) (n/16+1) f := by
  apply Subtype.ext
  change (Hilbert.tests q).expand _ _ = ∑ j ∈ range (n/16+1+1),
    contribution hk (box (3*n/4)) j f
  rw [expand_energy hh]
  simp only [atom,contribution,← translate_atom hk hh]
  rw [sum_comm,sum_comm (s := range (n/16+1+1))]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_sum,← map_sum,canon_sum,Sample.sum_slice]
  rfl

def trimmed (hk : K.push q = q) (s : ℕ) (x : regular hk) :=
  sumAt hk (box (3*combine s m/4)) (combine s m/16+1) x

theorem trimmed_read (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hh : Homogeneous q) (e : Estimates hk) (x : regular hk)
    (f : Test A n) (h : n ≤ s) (k : ℕ) :
    read (density e (trimmed hk s x)) (box s) (inject hk n f) (Finsupp.single () k) =
      inject hk s (Update.posterior hc hq s k (canon hq x.val) (lift h f)) := by
  rw [trimmed,← energy_eq hk hh hq,← Cylinder.inject_lift hk h f]
  exact exact_read hc hq e _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
