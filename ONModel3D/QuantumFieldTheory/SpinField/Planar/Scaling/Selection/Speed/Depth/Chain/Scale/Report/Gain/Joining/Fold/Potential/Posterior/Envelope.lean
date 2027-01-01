module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Norm

/-! Individual real moment estimates and the whole jet cost are interchangeable up to the number of coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

namespace Posterior

open MeasureTheory Filter Finset NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Step input span)
open Actual.Reverse (Row Test normAt lift)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k n M N : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ C D ρ : ℝ}

set_option maxHeartbeats 750000

open Meet.Green (discount discount_pos)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {R : ℕ → ℕ}
    {u v : ℕ → ℕ → Letters A} {U W : ℕ → X → ℕ → Rule A}

open Actual.Jet (Tame Panel curve)
open Actual.Update.Power (Pair extract)
open Actual.Ancestor.Marginal (energySeries energy_zero)
open Actual.Ancestor.Marginal.Grade (path quotient response_expansion convolution)
open Meet.Taylor (table kernel response)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open WordJet (Direction)
open PowerSeries (C coeff)

open WordJet WordJet.Refine WordJet.Shield
open Update.Ring (moment_iff)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)


variable {g : Word A n → Direction} (hp : ∀ S x, 0 < entries p S x)

theorem from_jet (hk : 0 < k) (h : BoundedJet (table p hp (box n)) d k D g) :
    Envelope p d k D g := by
  intro j hj
  rw [← moment_iff hp hk]
  unfold BoundedJet at h
  refine h.dom fun x => ?_
  rw [abs_of_nonneg (apply_nonneg (testNorm d 1) (g x))]
  simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
    coeff_le_radius realNorm d 1 hj (g x)

theorem Envelope.jet (hk : 0 < k) (h : Envelope p d k D g) :
    BoundedJet (table p hp (box n)) d k (((d:ℝ)+1)*D) g := by
  let F (i : ℕ) (x : Word A n) := |coeff i (g x)|
  have he : (fun x => testNorm d 1 (g x)) = ∑ i ∈ range (d+1), F i := by
    funext x
    simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one,F,Finset.sum_apply]
  rw [BoundedJet,he,moment_iff hp hk]
  refine (norm_sum p hk F _).trans ?_
  have hb (i : ℕ) (hi : i ∈ range (d+1)) : normAt p k (F i) ≤ D := by
    rw [← moment_iff hp hk]
    have hu := (moment_iff hp hk _).mpr (h i (mem_range_succ_iff.mp hi))
    exact hu.dom fun x => by simp only [F,abs_abs,le_refl]
  simpa only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
    sum_le_card_nsmul _ _ D hb

theorem Envelope.lifted (h : Envelope p d k D g) (hn : n ≤ N) :
    Envelope p d k D (crop hn g) := by
  intro j hj
  change normAt p k (lift hn (fun x => coeff j (g x))) ≤ D
  rw [Reverse.normAt_lift]
  exact h j hj

theorem Envelope.mono (h : Envelope p d k D g) {j r : ℕ} (hj : j ≤ d)
    (hr : r ≤ k) (hC : D ≤ C) : Envelope p j r C g :=
  fun i hi => (Reverse.normAt_mono p hr _).trans ((h i (hi.trans hj)).trans hC)

include hp in
theorem Envelope.right {f : Word A n → ℝ} (hk : 0 < k) (h : Envelope p d k D g)
    (hf : ∀ x, |f x| ≤ 1) : Envelope p d k D (fun x => g x * PowerSeries.C (f x)) := by
  intro j hj
  rw [← moment_iff hp hk]
  refine ((moment_iff hp hk _).mpr (h j hj)).dom fun x => ?_
  rw [PowerSeries.coeff_mul_C,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x)

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
