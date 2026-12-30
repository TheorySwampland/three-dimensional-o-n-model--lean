module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Interpolation

/-! The decay of a repeated difference persists in every fixed integral moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

variable {β : ℝ} {X Y : Observable}

theorem wall_sub (β : ℝ) (R : ℕ) (hX : Continuous X) (hY : Continuous Y) :
    gibbsAverage β (box (R-1)) (X-Y) =
      gibbsAverage β (box (R-1)) X - gibbsAverage β (box (R-1)) Y := by
  funext σ
  exact integral_sub' ((IsBoundedObservable.of_continuous hX).integrable
    (updateLaw β (box (R-1)) σ)) ((IsBoundedObservable.of_continuous hY).integrable _)

theorem power {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ∃ (b F : ℕ) (C : ℝ), 2 ≤ b ∧ 64*m+9 ≤ F ∧ 0 < C ∧ ∀ β ν, Row β ν →
      ∀ d r R : ℕ, 1 ≤ d → b ≤ r → 2*(F*(d*r)) ≤ R →
      ∀ X : Observable, Continuous X → DependsOn X (box r : Set Site) →
        (R:ℝ)^m * high β p (diff d r m X) R ^ p ≤
          C * ((d*r : ℕ):ℝ)^m * normMoment β r p X := by
  obtain ⟨b,F,C,hb,hF,hC,he⟩ := first m
  refine ⟨b,F,(2^m)^p*C,hb,hF,by positivity,?_⟩
  intro β ν hν d r R hd hr hR X hX hdX
  have hR₀ : 0 < R := lt_of_lt_of_le (by
    have : 0 < r := by omega
    have : 0 < F := by omega
    positivity) hR
  have hu : 0 < (R:ℝ)^m := by positivity
  let T := fun Y => gibbsAverage β (box (R-1)) (diff d r m Y)
  let A := C * ((d*r:ℕ):ℝ)^m / (R:ℝ)^m
  have hc (Y : Observable) (hy : Continuous Y) : Continuous (T Y) :=
    continuous_update _ (diff_continuous d r m hy)
  have hs (Y Z : Observable) (hy : Continuous Y) (hz : Continuous Z) :
      T (Y-Z) = T Y - T Z := by
    unfold T
    rw [difference_sub,wall_sub β R (diff_continuous d r m hy) (diff_continuous d r m hz)]
  have ht (Y : Observable) (_ : Continuous Y) (t : ℝ) (_ : 0 ≤ t) (h : ∀ σ, |Y σ| ≤ t)
      (σ : SpinConfiguration 2) : |T Y σ| ≤ 2^m * t :=
    Detect.Displacement.Report.estimate R (diff_abs d r m h) _
  have ho (Y : Observable) (hy : Continuous Y) (hdY : DependsOn Y (box r : Set Site)) :
      (∫ σ, |T Y σ| ∂(freeCube β R).toMeasure) ≤ A * ∫ σ, |Y σ| ∂(freeCube β r).toMeasure := by
    change prediction β (diff d r m Y) R ≤ _
    unfold A
    rw [div_mul_eq_mul_div,le_div_iff₀ hu,mul_comm]
    simpa only [normMoment,pow_one] using he β ν hν d r R hd hr hR Y hy hdY
  rw [high_pow β (by omega : 0 < p)]
  refine (mul_le_mul_of_nonneg_left
    (operator hp (freeCube β r) (freeCube β R) T (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      hc hs ht ho hX hdX) hu.le).trans_eq ?_
  unfold normMoment A
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
