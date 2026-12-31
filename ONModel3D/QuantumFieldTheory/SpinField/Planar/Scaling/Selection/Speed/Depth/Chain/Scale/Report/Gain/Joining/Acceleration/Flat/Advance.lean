module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Expansion

/-! A common isolated-site operator and the registered
packet update preserve the homogeneous sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Acceleration.Bundle (Activity Sheet)
variable {a m : ℕ} {H δ q : ℝ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Scheme X₀.F u r H δ m a)
    (hp : Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)


theorem advance_homogeneous (t : ℝ) (x : Activity X₀.F u r)
    (hx : x ∈ Bundle.homogeneous X₀.F u r (q^2)) :
    advance X₀ g hp curve t x ∈ Bundle.homogeneous X₀.F u r (q^2) := by
  rw [advance,Multi.substitute,Bundle.prepare,Bundle.duplicate_apply]
  apply Bundle.Expansion.homogeneous_run
  intro l z X Y e hn
  exact coefficient_slide g η
    (x := (x,Bundle.repeatAlong id (X₀.arc n (curve t)) x.1))
    hx (Bundle.flat_repeat id _ _ (Bundle.homogeneous_project _ hx)) hp e hn l


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
