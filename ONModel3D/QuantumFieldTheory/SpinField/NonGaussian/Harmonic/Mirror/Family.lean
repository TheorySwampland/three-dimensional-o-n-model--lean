module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Result

/-! Use a common reflection family for the two orientations of a short edge and a coincident edge for the ordinary spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror

open MeasureTheory Threshold Dipole Bridge
open NearLeg.Label NearLeg.Mirror
open Qualification (amplitude amplitude_pos)
open Dipole.Label (Far)
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y u v w : Site} {l r d : ℕ}
    {B C U δ : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram ProbabilityTheory
open XY (evaluation)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)
open Critical (rotate)
open QFTInfra.LatticeMaximalCorrelation (Normal.axis)

def Kind (r : ℕ) (b : Bool) (x u : Site) := if b then Edge r x u else u = x
def signals (r : ℕ) (b : Bool) (x : Site) (F : SpinConfiguration 2 → ℝ) :=
  ∃ u, Kind r b x u ∧ F = signal x u

variable {b e : Bool}

theorem Kind.move (h : Kind r b x u) (a : Site) : Kind r b (a+x) (a+u) := by
  cases b
  · exact congrArg (a+·) (show u = x from h)
  exact Edge.translate h a

theorem Kind.mirror (h : Kind r b x u) (n : Normal) (k : ℤ) :
    Kind r b (n.mirror k x) (n.mirror k u) := by
  cases b
  · exact congrArg (n.mirror k) (show u = x from h)
  exact Edge.reflect h n k

theorem Kind.localize (h : Kind r b x u) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    IsLocalL2 ν.toMeasure (Metric.closedBall x (r:ℝ)) (signal x u) := by
  have hu : dist u x ≤ r := by
    cases b
    · rw [show u = x from h,dist_self]; positivity
    exact (show Edge r x u from h).length.le
  refine ⟨(continuous_signal ..).measurable,square ..,fun σ τ he => ?_⟩
  simp only [signal,phase,he u (Metric.mem_closedBall.mpr hu),
    he x (Metric.mem_closedBall_self (Nat.cast_nonneg _))]

theorem family (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) (b : Bool) :
    Harmonic.Prediction.Family ν.toMeasure r (signals r b) := by
  refine ⟨(reflected hν).1,?_,?_,?_,?_⟩
  · rintro x _ ⟨u,h,rfl⟩
    exact h.localize ν
  · rintro x _ ⟨u,h,rfl⟩
    rw [← covariance_self (continuous_signal x u).measurable.aemeasurable,pair hν,
      div_self',corr_one]
    norm_num
  · rintro x _ ⟨u,h,rfl⟩ a
    exact ⟨_,h.move a,rfl⟩
  rintro x _ ⟨u,h,rfl⟩ n _ k
  exact ⟨_,h.mirror n k,rfl⟩

theorem character_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (x y v u : Site) :
    corr ν (character x u / character y v) = mixed ν x y v u := by
  have he : character x u / character y v =
      evaluation x ^ 2 / evaluation y ^ 2 * (evaluation v / evaluation u) := by
    unfold character
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror
end
