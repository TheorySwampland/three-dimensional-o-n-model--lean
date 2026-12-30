module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Dominated

/-! Isolate the ordinary part of the measured derivative. A moving
center admits an integrable majorant whose total mass is continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Cap
open Equator.Quiet.Sphere (chord smooth_weight)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

def regularPart (ε : ℝ) (b : Point 2 → ℝ) (z : Point 2) (K : Point 2 → ℝ) (q : Point 2) :=
  (b q - b z * plateau ε q) * K q

def control (ε C : ℝ) (b : Point 2 → ℝ) (z q : Point 2) :=
  density 3 z * C * density 3 q * loss ε * oscillation z b q

variable {b : Point 2 → ℝ} {B ε C : ℝ} {H : Chart}

theorem Chart.Regular.integrable (h : H.Regular) (ε : ℝ) (hb : Continuous b) :
    Integrable (regularPart ε b H.center H.kernel) :=
  h.test_integrable (hb.sub (continuous_const.mul (plateau_smooth ε).continuous))

theorem Chart.Estimate.dominated (he : H.Estimate ε C) (hε : 0 < ε) (hC : 0 ≤ C)
    (hz : ε ≤ chord 0 H.center) (b : Point 2 → ℝ) :
    ∀ᵐ q ∂volume, |regularPart ε b H.center H.kernel q| ≤ control ε C b H.center q := by
  filter_upwards [he.body, volume.ae_ne 0, volume.ae_ne H.center] with q hq hq₀ hqz
  have hm := mul_nonneg (mul_nonneg (density_pos 3 H.center).le hC) (density_pos 3 q).le
  exact separation_bound hε hz hm hq₀ hqz hq b

private theorem control_eq (ε C : ℝ) (b : Point 2 → ℝ) (z q : Point 2) :
    control ε C b z q =
      density 3 z * C * loss ε * (density 3 q * oscillation z b q) := by
  simp only [control, mul_assoc, mul_left_comm, mul_comm]

theorem control_integrable (hb : ContDiff ℝ 1 b) (hB : ∀ q, |b q| ≤ B) (h₀ : b 0 = 0)
    (ε C : ℝ) (z : Point 2) : Integrable (control ε C b z) := by
  refine ((integrable_area.mp (oscillation_integrable hb hB h₀ z)).const_mul
    (density 3 z * C * loss ε)).congr (.of_forall fun q => ?_)
  exact (control_eq ε C b z q).symm

theorem control_continuous (hb : Continuous b) (ε C : ℝ) {z q : Point 2} (hq : q ≠ z) :
    ContinuousAt (fun y => control ε C b y q) z := by
  have hu : ContinuousAt (fun y => singular (chord y q)) z := by
    simp only [singular, chord_comm _ q]
    exact (smooth_chord q).continuous.continuousAt.rpow_const (.inl (chord_positive hq).ne')
  exact ((((smooth_weight 3).continuous.continuousAt.mul continuousAt_const).mul
    continuousAt_const).mul continuousAt_const).mul
      (continuousAt_const.add (hu.mul (continuousAt_const.sub hb.continuousAt).abs))

theorem control_mass (hb : ContDiff ℝ 1 b) (hB : ∀ q, |b q| ≤ B) (h₀ : b 0 = 0)
    (ε C : ℝ) : Continuous (fun z => ∫ q, control ε C b z q) := by
  have he (z : Point 2) : (∫ q, control ε C b z q) =
      density 3 z * C * loss ε * (cost z b - |b z|) := by
    simp only [control_eq, integral_const_mul, cost, add_sub_cancel_left, integral_area]
  simp only [he]
  exact (((smooth_weight 3).continuous.mul continuous_const).mul continuous_const).mul
    ((continuous_cost hb hB h₀).sub hb.continuous.abs)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
