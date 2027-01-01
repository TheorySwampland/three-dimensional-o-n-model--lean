module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Bench
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Counter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Post the actual physical scalar on a guard at each aperture. A single
macroscopic calibration bounds the correction on both apertures. -/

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
open Source.Insertion (driveTest)

variable {D E m L B₀ : ℝ} {W : Point 2 → ℝ}
open Equator.Quiet.Profile.Insertion (Rate)
open Source.Expansion (counter counter_nonneg counter_le)

variable {T : Rate F.ν} {l c a₀ σ x U : ℝ}

theorem guard_price (h : F.Transition T r r c a₀ σ x) (hr : F.Ready P r)
    (hp : Power X 1 P.A) (hc : Power X 1 (64^4*c)) (ha : Power X 1 a₀)
    (hi : Power X 1 r⁻¹) (z : Site) :
    ∃ q : Hole, q.x = z ∧ q.value = shift z F.A ∧
      F.Fits q r ∧ Power X 20 (P.A*q.charge) := by
  obtain ⟨hl,hq⟩ := (hr.segment le_rfl le_rfl hr.small).fits le_rfl z
    h.prepared.scalar.bounded h.prepared.inner_scalar
  refine ⟨⟨z,_,F.A,hl,h.prepared.scalar.bounded,h.prepared.inner_scalar⟩,rfl,rfl,hq,
    (hp.mul ?_).weaken (show 1+6 ≤ 20 by decide)⟩
  have hr' := hr.positive
  have hv : r^(-σ) ≤ r⁻¹ :=
    (rpow_le_rpow_of_exponent_ge hr' h.prepared.radius.2
      (neg_le_neg h.power.2)).trans_eq (by rw [Real.rpow_neg hr'.le,Real.rpow_one])
  refine (((hc.mul ha).mul hi).mul (hi.pow 3)).mono (prediction_nonneg _ _) ?_
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact h.prepared.price.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg hc.nonneg ha.nonneg))

theorem aperture (h : Source.Cloud.Slice F c a₀ σ x l) (hl : F.Ready P l)
    (hh : l ≤ r) (hs : 8*r ≤ 1) (hp : Power X 1 P.A)
    (hc : Power X 1 (64^4*c)) (ha : Power X 1 a₀) (hi : Power X 1 l⁻¹)
    (hd : Power X 1 (counter T c U)) (ho : Power X 1 |codim F.ν F.t|)
    (hu : |F.correction 1 0 0/a₀| ≤ U) : Arm F P r X := by
  have hr := hl.extend hh hs
  have he : r ≤ 1 := by linarith only [hs]
  have hb := h.chain T r ⟨hh,he⟩ r ⟨le_rfl,by linarith only [hr.positive]⟩
  have hj := hi.mono (inv_nonneg.mpr hr.positive.le)
    (by simpa only [one_div] using one_div_le_one_div_of_le hl.positive hh)
  refine ⟨hr,?_,guard_price hb hr hp hc ha hj⟩
  have hv := counter_le h hu ⟨le_refl l,hh⟩ he T
  rw [Real.rpow_neg hl.positive.le,Real.rpow_one,abs_div,abs_of_pos h.size,
    div_le_iff₀ h.size] at hv
  refine ((((hd.mul hi).mul ha).add ho).weaken (show 4 ≤ 20 by decide)).mono
    (abs_nonneg _) ?_
  have hw : F.count r - 3 = F.correction r 0 0 - codim F.ν F.t := by
    rw [Frame.correction,Pi.zero_apply,add_zero]
    ring
  rw [hw]
  exact (abs_sub ..).trans (add_le_add hv le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
