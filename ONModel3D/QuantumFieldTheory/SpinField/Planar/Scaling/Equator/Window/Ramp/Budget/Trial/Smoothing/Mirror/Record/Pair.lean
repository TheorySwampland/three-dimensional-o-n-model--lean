module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record.Integrate
import Mathlib.Tactic.Ring

/-! The signed joint record recovers the original free weight with
the two observed bond likelihoods attached. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate

variable {Ω : Finset Site}
variable {o : ↥Ω} {s t : Side} {F G : Angles Ω → ℝ}

/-- The only part that still joins the two sides after both internal
edge weights have been put in the records. -/
def remainder (o : ↥Ω) (s t : Side) : Angles Ω → Angles Ω → ℝ :=
  joint (region Ω s.area) (region Ω t.area)
    (graphWeight (first o) (last o) (Uncolored.outside
      (region Ω s.area ∪ region Ω t.area) (first o) (last o) (XY.freeCoupling betaChi Ω Ω)))

theorem continuous_remainder (o : ↥Ω) (s t : Side) :
    Continuous (remainder o s t).uncurry :=
  (continuous_pinned _ (continuous_graphWeight _ _ _)).comp (continuous_fixAngles _)

variable (ω : BondState s.area) (ξ : BondState t.area)

theorem expand (o : ↥Ω) (F G : Angles Ω → ℝ) (a b : Angles Ω) :
    both o s t F G ω ξ a b =
    Cluster.inner o ω a * Cluster.inner o ξ b *
      applyTable o s F ω a (fun z => applyTable o t G ξ b (remainder o s t z)) /
      (copies Ω ^ 2 * total o) := by
  simp only [both, Pattern.pair, applyTable, Finset.mul_sum, mul_assoc]
  rfl

theorem integrate_signs (hs : Ready o s) (ht : Ready o t) (hd : Remote o s t)
    (hF : Continuous F) (hf : Reads s F) (hG : Continuous G) (hg : Reads t G) :
    (∫ a, ∫ b, both o s t F G ω ξ a b ∂XY.product ↥Ω ∂XY.product ↥Ω) =
      (∫ a, ∫ b, Cluster.inner o ω a * Cluster.inner o ξ b * (F a * G b) *
        remainder o s t a b ∂XY.product ↥Ω ∂XY.product ↥Ω) / total o := by
  have hb := Factor.boundary hd.disjoint hd.separate hs.boundary ht.boundary
  have hl (a c b : Angles Ω) (ha : ∀ i ∈ region Ω s.wall, a i = c i) :
      remainder o s t a b = remainder o s t c b := hb a b c b ha (fun _ _ => rfl)
  have hr (z b c : Angles Ω) (hb' : ∀ i ∈ region Ω t.wall, b i = c i) :
      remainder o s t z b = remainder o s t z c := hb z b z c (fun _ _ => rfl) hb'
  simp only [expand ω ξ, integral_div]
  rw [remove_both ω ξ hs ht hF hf hG hg (continuous_remainder o s t) hl hr,
    mul_div_mul_left _ _ (pow_pos (copies_pos Ω) 2).ne']

theorem weighted_reads (hs : Ready o s) (hf : Reads s F) :
    ∀ a b : Angles Ω, (∀ i ∈ region Ω s.area, a i = b i) →
      sample Ω (kernel ω) a * F a = sample Ω (kernel ω) b * F b := by
  intro a b h
  rw [sample_depends hs.inside (kernel_support ω) a b h,
    hf a b (fun _ hi => h _ (region_mono hs.window hi))]

theorem integrate_both (hs : Ready o s) (ht : Ready o t) (hd : Remote o s t)
    (hF : Continuous F) (hf : Reads s F) (hG : Continuous G) (hg : Reads t G) :
    (∫ a, ∫ b, both o s t F G ω ξ a b ∂XY.product ↥Ω ∂XY.product ↥Ω) =
      (∫ z, (sample Ω (kernel ω) z * F z * (sample Ω (kernel ξ) z * G z)) *
        induced betaChi o Ω z ∂XY.product ↥Ω) / total o := by
  have h₁ : Continuous fun z => sample Ω (kernel ω) z * F z :=
    (continuous_sample (continuous_kernel ω)).mul hF
  have h₂ : Continuous fun z => sample Ω (kernel ξ) z * G z :=
    (continuous_sample (continuous_kernel ξ)).mul hG
  rw [integrate_signs ω ξ hs ht hd hF hf hG hg]
  refine congrArg (· / total o) (Eq.trans ?_
    (Factor.integrate hd.disjoint hd.separate h₁ h₂ (weighted_reads ω hs hf)
      (weighted_reads ξ ht hg)))
  refine integral_congr_ae (.of_forall fun a => integral_congr_ae (.of_forall fun b => ?_))
  dsimp only [Cluster.inner, remainder]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record
end
