module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Probe

/-! The microscopic prefix and its mirror converge on the same sample. After this limit the compact cylinders are removed on the target field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open Planar.Recovery (location)
open Annulus (region beyond)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
variable {T : ℝ} {b r R : Spacing} {m : ℕ}

open Stress.Fixed Stress.Fixed.Construction
open Division (UnitTest)
open Finset
variable {c : Strip T} {n j k : ℕ}

namespace Draw

variable (w : Draw μ c)

def mirrorValue (μ : FieldLaw 2) (r : Spacing) (Y : Φ → ℝ) :=
  ∫ ω, Y ω * Y (reflect r.val ω) ∂μ.toMeasure

def mirrorSample (ν : ProbabilityMeasure Ω) (n : ℕ) (X : Observable) :=
  ∫ σ, X σ * X (σ ∘ axisReflection 2 (2 * (2 * n : ℕ))) ∂ν.toMeasure

theorem mirror_limit (hμ : Stress.ConformalLaw μ Δ) (hj : j < c.count) :
    Tendsto (fun n => mirrorValue μ (c.radius j) (history (w.test n) j)) atTop
      (𝓝 (mirrorValue μ (c.radius j) (history c.test j))) :=
  ((w.prefix_limit hj).mul ((w.prefix_limit hj).comp (reflected_law hμ _))).mean

theorem mirror_continuous (n : ℕ) (hj : j < c.count) :
    Continuous (fun q : Φ × ℝ => history (w.test n) j (reflect q.2 q.1)) :=
  continuous_finsetProd _ fun i hi => cylinder_reflect (w.localize n i
    (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hj))

theorem mirror_mesh (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ))
    (n : ℕ) (hj : j < c.count) :
    Tendsto (fun k => mirrorSample ν (extent (a k) (c.radius j))
      (history (w.probe S z (a k) n) j)) atTop
      (𝓝 (mirrorValue μ (c.radius j) (history (w.test n) j))) := by
  let H := history (w.test n) j
  let F (ω : Φ) (u : ℝ) := H ω * H (reflect u ω)
  have hc : Continuous (Function.uncurry F) :=
    ((w.prefix_continuous n hj).comp continuous_fst).mul (w.mirror_continuous n hj)
  have hu (ω : Φ) (u : ℝ) : F ω u ∈ Set.Icc (0:ℝ) 1 :=
    ((w.prefix_bound n hj).mul ((w.prefix_bound n hj).comp
      ((Meet.Restart.Tagged.Omit.measurable_rotate flip).comp
        (Annulus.measurable_move (offset u))))).2 ω
  refine (moving hS hl (round_radius ha (c.radius j)) hc hu).congr fun k => ?_
  unfold mirrorSample
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change F (sample S z (a k) σ) _ =
    H (sample S z (a k) σ) * H (sample S z (a k) (σ ∘ axisReflection 2
      (2 * (2 * extent (a k) (c.radius j) : ℕ))))
  rw [sample_reflect hS]

end Draw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
