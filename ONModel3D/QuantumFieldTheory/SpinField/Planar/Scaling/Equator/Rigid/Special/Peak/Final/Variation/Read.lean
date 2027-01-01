module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Single
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the transport field alone, with a central point, or outside a central hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}

open Source.Insertion (cov mean_sub mean_smul)

namespace Bench

variable (h : Bench F P R H A C X M n f g ω b)
include h

theorem fieldJet (hr : F.Ready P r) (hv : Motion R a) :
    Jet (n+1) (X^40) (fun t => Ward.scalar F a (affine f g t) (affine ω b t) *
      ratio F M f g t) := by
  refine (h.read (h.directPrice.twice.weaken (by decide)) (h.graph.reader hr h.room h.segment)
    hv).congr fun t _ => ?_
  rw [test,one_mul,Ward.scalar,h.normalize]

theorem sensorJet (hr : F.Ready P r) (hv : Motion R a) :
    Jet (n+1) (X^40) (fun t =>
      F.mean (affine f g t) (F.point 0 *
        F.field (Ward.variation F a (affine f g t) (affine ω b t))) * ratio F M f g t) := by
  refine (h.read (h.sensorPrice.twice.weaken (by decide)) (h.graph.point hr h.room h.segment)
    hv).congr fun t _ => ?_
  rw [test,h.normalize]

theorem holeJet (hr : Arm F P r X) (hv : Motion R a) :
    Jet (n+1) (X^40) (fun t =>
      F.mean (affine f g t) (slot F r 0 (affine f g t) *
        F.field (F.blank r 0 (Ward.variation F a (affine f g t) (affine ω b t)))) *
          ratio F M f g t) := by
  obtain ⟨q,hq,hv',hf,hk⟩ := hr.guard 0
  refine (h.read (hk.twice.mul h.directPrice)
    (h.graph.guarded hr.ready h.room h.segment hf) hv).congr fun t _ => ?_
  rw [blankTest,test,hq,hv',Source.Expansion.affine_blank,← Source.Expansion.remove_left
    h.segment.smooth (Source.Expansion.compact h.segment.base h.segment.direction t),
    h.normalize]
  rfl

theorem compact_variation (hv : Motion R a) (t : ℝ) :
    CompactSource (Ward.variation F a (affine f g t) (affine ω b t)) := by
  have hx := lamp_continuous h.segment.free ((continuous_const (y := F.t)).add h.optical)
    h.direction t
  rw [variation_eq F h.base h.tangent]
  exact (Source.Expansion.compact (h.base.transport hv).compact
    (h.tangent.transport hv).compact t).sub (compact_mul (Source.Expansion.compact
      (h.base.weight hv).compact (h.tangent.weight hv).compact t) hx)

end Bench

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
