module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Region
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The real conditional row transports each centered coefficient through the empty annulus. Its cost depends on the preceding free mass and a uniform residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Filter Finset Real WordJet PowerSeries TreeJet
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open TreeJet.Scalar (slice)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site}
    {r δ η θ M K D : ℝ} {k : ℕ} {f : I → Direction}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    (h : Region ν Q R T P z n m b M D θ η)
include h

theorem Region.coefficient (hK : 0 ≤ K) (hf : ∀ y, testNorm k r (f y) ≤ K)
    {i : ℕ} (hi : i ∈ range (k+1)) :
    (T.reference P z b b).absMean (slice r (Q.plain T R (trim Q R f)) i) ≤
      M*(D*θ*M) * (R.reference P z n b).absMean (slice r f i) + η*(2*K) := by
  rw [slice_plain]
  refine (h.residual.previous (h.positive.trans_le h.inner) h.outer h.forward
    h.housed_mid h.remote _ (mul_nonneg zero_le_two hK)
    (Scalar.slice_bound (trim_le Q R hf) hi) b).trans ?_
  refine add_le_add ?_ le_rfl
  change M * prediction (R.shifted P z (slice r (trim Q R f) i)) m ≤ _
  rw [centered h.free h.measured,mul_assoc M (D*θ*M),mul_assoc (D*θ)]
  exact mul_le_mul_of_nonneg_left (h.saving _) (zero_le_one.trans h.forward.1)

theorem Region.plain (hK : 0 ≤ K) (hf : ∀ i, testNorm k r (f i) ≤ K) :
    (T.reference P z b b).mass k r (Q.plain T R (trim Q R f)) ≤
      M*(D*θ*M) * (R.reference P z n b).mass k r f + (k+1:ℝ)*(η*(2*K)) := by
  rw [← Scalar.Charge.sum_mean,← Scalar.Charge.sum_mean,Scalar.lift,Scalar.lift]
  refine (sum_le_sum fun i hi => h.coefficient hK hf hi).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
