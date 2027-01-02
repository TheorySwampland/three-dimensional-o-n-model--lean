module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Perturb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Center before each prediction and charge the smaller radius. Both parts now gain one factor of the gap parameter. -/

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

theorem Region.step (hr : 0 ≤ r) (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (he : 0 ≤ η) (hK : 0 ≤ K) (hf : ∀ i, testNorm k r (f i) ≤ K) :
    (T.reference P z b b).mass k (θ*r) (Q.predict T R k r δ (trim Q R f)) ≤
      rate M D*θ * (R.reference P z n n).mass k (θ*r) f + loss k*(η*K) := by
  have hf' (i : I) : testNorm k (θ*r) (f i) ≤ K :=
    (Exchange.reduce (mul_nonneg h.lower hr) (mul_le_of_le_one_left hr h.upper) k _).trans (hf i)
  refine ((T.reference P z b b).mass_sub k (θ*r) _
    (Q.plain T R (trim Q R f))).trans ?_
  exact collect he hK h.upper (h.plain hK hf') (h.perturb hr hd hu hK hf')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
