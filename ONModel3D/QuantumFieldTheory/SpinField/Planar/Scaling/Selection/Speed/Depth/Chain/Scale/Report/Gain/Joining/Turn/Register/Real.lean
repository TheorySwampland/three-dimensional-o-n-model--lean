module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Differential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Real

/-! The nonlinear transfer with independently chosen sites satisfies
the same accelerated law with the original initial data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

open Filter
open scoped Topology


open Acceleration
open Acceleration.Cluster (Scheme Paid)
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

def advance (t : ℝ) (x : Activity X₀.F u r) :=
  Multi.substitute (expansion g η hp).series (Bundle.prepare X₀ r n curve) t x

theorem real (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (w : Lag.Collar X₀.F u r (r*δ/10) a)
    (seed : Multi.Series V (Activity X₀.F u r))
    {J : V →L[ℝ] Sheet Site (Mass X₀.F u)}
    (hi : ∀ x, seed.terms 1 (fun _ => (0,x)) = (J x,0)) :
    Multi.Law J (Bundle.forward w X₀.m m n) (X₀.F.ratio.val^(a+n)) d
      seed.run (advance X₀ g hp curve) :=
  Bundle.law X₀ seed (expansion g η hp).series h₀ ha (residual_bound g η hp) hi
    (first g η hp X₀.m w)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
