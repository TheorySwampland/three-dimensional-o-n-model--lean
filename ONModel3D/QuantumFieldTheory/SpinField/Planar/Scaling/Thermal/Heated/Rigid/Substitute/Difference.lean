module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Bound

/-! The initial high moment of a residual uses subadditivity.
Its critical mirror at later distances uses only a first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Dose
open Dose.Scalar (Test meter remove reference)
open Heated.Insertion (Base)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : Observable} {r n j k : ℕ} {A C ε : ℝ}


open Stress.Fixed.Shell (mirror)
open Heated.Insertion (centered centered_continuous centered_depends)
open Truncate (Strong high high_pow high_nonneg)
open Detect (Row)

variable {G : Observable} {R s : ℕ} {β a B : ℝ}


private theorem square_left (x y : ℝ) : |x-y|^128 ≤ 2^128 * (|x|^128 + |y|^128) := by
  have h : |x-y| ≤ 2 * max |x| |y| := (abs_sub _ _).trans (by
    rw [two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..))
  refine (pow_le_pow_left₀ (abs_nonneg _) h 128).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total |x| |y| with hx | hx
  · rw [max_eq_right hx]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left hx]
  exact le_add_of_nonneg_right (by positivity)

theorem high_sub (hF : Continuous F) (hG : Continuous G) (hA : 0 ≤ A)
    (hf : high β 128 F r ≤ A) (hg : high β 128 G r ≤ A) :
    high β 128 (F-G) r ≤ 4*A := by
  let X := Detect.gibbsAverage β (box (r-1)) F
  let Y := Detect.gibbsAverage β (box (r-1)) G
  let ρ := Detect.freeCube β r
  have hc : Continuous X := continuous_update _ hF
  have hd : Continuous Y := continuous_update _ hG
  have hx := (IsBoundedObservable.of_continuous (hc.abs.pow 128)).integrable ρ
  have hy := (IsBoundedObservable.of_continuous (hd.abs.pow 128)).integrable ρ
  have he : Detect.gibbsAverage β (box (r-1)) (F-G) = X-Y := by
    funext σ
    exact integral_sub ((IsBoundedObservable.of_continuous hF).integrable _)
      ((IsBoundedObservable.of_continuous hG).integrable _)
  have hp : 0 < 128 := by decide
  have h₁ := pow_le_pow_left₀ (high_nonneg ..) hf 128
  have h₂ := pow_le_pow_left₀ (high_nonneg ..) hg 128
  rw [high_pow β hp] at h₁ h₂
  refine le_of_pow_le_pow_left₀ hp.ne' (by positivity) ?_
  rw [high_pow β hp,he]
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    ((hx.add hy).const_mul ((2:ℝ)^128)) (.of_forall fun σ => square_left (X σ) (Y σ))).trans ?_
  simp only [integral_const_mul,Pi.add_apply,integral_add hx hy]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : 0 ≤ (2:ℝ)^128)).trans ?_
  rw [← two_mul,← mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem start (hA : 0 < A) (hB : 0 < B) (ha : |a| ≤ A)
    (hf : Continuous F) (hr : 0 < r)
    (hx : DependsOn F (box r : Set Site))
    (hF : high β 128 F r ≤ B * Unit.p ν r)
    (hG : high β 128 (centered μ 0) r ≤ B * Unit.p ν r) :
    Continuous (remove μ a F) ∧ DependsOn (remove μ a F) (box r : Set Site) ∧
      high β 128 (remove μ a F) r ≤ (4*(1+A)*B) * Unit.p ν r := by
  have hc := (centered_continuous μ 0).const_smul a
  have hp := Unit.p_nonneg ν r
  refine ⟨hf.sub hc,fun σ τ he => congrArg₂ (· - ·) (hx he)
    (congrArg (a * ·) (Scalar.reference_support μ hr he)),?_⟩
  refine (high_sub hf hc (by positivity : 0 ≤ (1+A)*(B*Unit.p ν r))
    (hF.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hA.le))) ?_).trans_eq
    (by ring)
  rw [Ground.high_smul _ _ (by decide : 0 < 128)]
  exact mul_le_mul (ha.trans (le_add_of_nonneg_left zero_le_one)) hG (high_nonneg ..)
    (by positivity)

theorem critical_mirror (b : Base ν S hS p) :
    ∃ M > (0:ℝ), ∀ r s, 0 < r → 8*r < s → ∀ F, Test ν r F →
      mirror ν F s ≤ M * Scalar.size ν r F * Unit.p ν r := by
  obtain ⟨M,hM,h⟩ := Detect.mirror_bound_of_twist Current.bounded_twist
  refine ⟨M,hM,fun r s hr hs F hF => ?_⟩
  rw [Scalar.size,Heated.Insertion.Axis.prediction_critical hF.scalar.bounded.1,
    mul_assoc,div_mul_cancel₀ _ (Unit.p_pos b.free r).ne']
  exact h _ ν (Heated.Insertion.Axis.critical_row b.free) r hr F hF.scalar.bounded
    (dependsOn_box_mono (by omega) hF.support) s hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
