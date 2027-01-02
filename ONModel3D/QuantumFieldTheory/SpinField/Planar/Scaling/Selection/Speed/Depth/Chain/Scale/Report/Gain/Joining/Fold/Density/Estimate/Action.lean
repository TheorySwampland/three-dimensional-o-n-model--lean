module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Estimate.Kernel

/-! Linearity identities for the full reverse step and the difference of two insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Estimate

open Finset Reference
open PowerSeries (coeff constantCoeff)
open WordJet (Direction)
open Actual Actual.Ancestor
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Power (Pair)
open Potential.Posterior (Envelope tableAt channel background from_jet)
open Backward (kernel covariance)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)
open Marginal.Correction (reciprocal)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N n s k r : ℕ} {K : Channel (width m) A}
    {p q : Letters A} {C D E : ℝ}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) (y : ℕ → Pair A s)

variable {f g : Word A (combine N m) → Direction}

theorem minus :
    kernel hc hp y N (f-g) = kernel hc hp y N f - kernel hc hp y N g := by
  funext z
  simp only [kernel,Pi.sub_apply,reverseStep,WordJet.Shield.average,
    mul_sub,sum_sub_distrib,sub_mul]

theorem sum {I : Type} (u : Finset I) (v : I → Word A (combine N m) → Direction) :
    kernel hc hp y N (∑ c ∈ u, v c) = ∑ c ∈ u, kernel hc hp y N (v c) := by
  funext z
  simp only [kernel,Finset.sum_apply,reverseStep,WordJet.Shield.average,mul_sum]
  rw [sum_comm,Finset.sum_mul]

theorem change {v : Word A (combine N m) → Direction} :
    covariance hc hp y N (v-f) g =
      covariance hc hp y N v g - covariance hc hp y N f g := by
  rw [covariance,covariance,covariance,sub_mul,minus,minus,mul_sub]
  exact sub_sub_sub_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Estimate
end
