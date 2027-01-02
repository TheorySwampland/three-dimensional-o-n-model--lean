module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Offset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass the centered comparison through the same ring as the free-box estimate. The uniform bound is used only to pay residual errors. -/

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

variable {U V : Set Site} {X : (↥S → A) → Direction}
    {c e a c' e' a' : ℝ}

theorem rate_nonneg (hm : 1 ≤ M) (hd : 0 ≤ D) : 0 ≤ rate M D := by
  have := zero_le_one.trans hm
  unfold rate
  positivity

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem advance (h : Region ν Q R T P z n m b M D θ η)
    (hU : U ⊆ V) (ha : Passage Q k r δ η V T R)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (he : 0 ≤ η)
    (g : Offset Q R P z n k r θ U X c e a) :
    Offset Q T P z b k r θ V X (6*c) (e+η*(2*c)) (rate M D*θ*a + loss k*(η*c)) := by
  obtain ⟨v,f,hf,hp⟩ := g
  have hc := hf.link.left.nonneg
  have hm := rate_nonneg h.forward.1 h.factor
  have hj := trim_prediction (hf.mono hU le_rfl le_rfl)
  refine ⟨_,_,(hj.advance ha hd hu he).mono (Set.Subset.refl _) (le_of_eq (by ring))
    le_rfl,?_⟩
  exact (h.step hr hd hu he hc hf.bound).trans
    (add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg hm h.lower)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
