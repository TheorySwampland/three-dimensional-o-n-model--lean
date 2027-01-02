module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Region
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Price the positive-order correction in the same free box as the plain row. Only the actual mean of the preceding report is subtracted. -/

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

theorem Region.perturb (hr : 0 ≤ r) (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (hK : 0 ≤ K) (hf : ∀ i, testNorm k (θ*r) (f i) ≤ K) :
    (T.reference P z b b).mass k (θ*r)
      (Q.predict T R k r δ (trim Q R f) - Q.plain T R (trim Q R f)) ≤
    3*θ * (M*((1+M)*(R.reference P z n b).mass k (θ*r) f) + η*(2*K)) := by
  have hp := h.lower
  have hm := zero_le_one.trans h.forward.1
  have ha := h.residual.mass h.positive (h.inner.trans h.outer) h.forward h.housed
    (trim Q R f) (mul_nonneg zero_le_two hK) (trim_le Q R hf) b
  have hc := trim_mass h.free h.measured h.positive h.forward h.housed
    (b := b) k (θ*r) f
  let V := T.reference P z b b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ha.trans (add_le_add (mul_le_mul_of_nonneg_left hc hm) le_rfl)) (by positivity))
  simp only [Scalar.Charge.mass,Scalar.Charge.mean,Pi.sub_apply,mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [mul_left_comm (3*θ)]
  exact mul_le_mul_of_nonneg_left (change hr hp h.upper hd hu _ o) (V.positive o)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Finset WordJet PowerSeries TreeJet
open scoped Classical

def rate (M D : ℝ) := M*(D*M) + 3*M*(1+M)

def loss (k : ℕ) := 2*(k+1:ℝ) + 6

theorem collect {p q M D θ η K a : ℝ} {k : ℕ}
    (he : 0 ≤ η) (hK : 0 ≤ K) (hu : θ ≤ 1)
    (hp : p ≤ M*(D*θ*M)*a + (k+1:ℝ)*(η*(2*K)))
    (hq : q ≤ 3*θ * (M*((1+M)*a) + η*(2*K))) :
    p + q ≤ rate M D*θ*a + loss k*(η*K) := by
  unfold rate loss
  linarith only [hp,hq,mul_le_mul_of_nonneg_right hu (mul_nonneg he hK)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
