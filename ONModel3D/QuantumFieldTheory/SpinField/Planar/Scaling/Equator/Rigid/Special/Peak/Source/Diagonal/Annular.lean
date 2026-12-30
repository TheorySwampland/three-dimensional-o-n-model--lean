module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Annulus

/-! With a positive regularization one may integrate the entire
motion in the logarithmic variation. The resulting integral is
exactly the annular response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Insertion (regularPart plateau)

variable {K : Kernel} {m : Point 2 → ℝ} {F : PairField} {d T s ε C ρ : ℝ}

theorem speed_integrable (n : ℝ) (hρ : 0 < ρ) (z q : Point 2) :
    Integrable (fun x : SampleSpace => speedShift n ρ 0 z x.2 q) sampling := by
  have hi : Integrable (Motion.velocity ρ q z) duration :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((velocity_continuous hρ q z).intervalIntegrable _ _)
  simpa only [sampling, speedShift, speedTest, add_zero] using
    ((hi.const_mul (Cap.window n q)).comp_snd sensor)

theorem speed_integral (n : ℝ) (hρ : 0 < ρ) (z q : Point 2) :
    (∫ x, speedShift n ρ 0 z x.2 q ∂sampling) = Cap.localized n ρ z q := by
  rw [sampling, integral_fun_snd (fun u => speedShift n ρ 0 z u q), probReal_univ, one_smul]
  simp only [speedShift, speedTest, add_zero, integral_const_mul]
  rw [duration, ← intervalIntegral.integral_of_le zero_le_one, integral_velocity hρ, Cap.localized]

theorem part_integral (K : Kernel) (ε n : ℝ) (hρ : 0 < ρ) (z q : Point 2) :
    (∫ x, partAt K ε n ρ Prod.snd 0 ((x,q),z) ∂sampling) =
      regularPart ε (Cap.localized n ρ z) z (K z) q := by
  simp only [partAt, regularPart, Pi.zero_apply, integral_mul_const,
    integral_sub (speed_integrable n hρ z q)
      ((speed_integrable n hρ z z).mul_const (plateau ε q)), speed_integral n hρ]

theorem Representation.average_regularized (h : Representation F d T ε C K m)
    (n : ℝ) (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    average K m ε n 0 ρ = ∫ z, Cap.outside ε z * Cap.slope F d T z (Cap.localized n ρ z) := by
  obtain ⟨H⟩ := window_bound n
  have hr : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  have ha : ∀ᵐ x ∂sampling, ‖(0 : SampleSpace → Point 2) x‖ ≤ H.δ :=
    .of_forall fun _ => by simpa using H.gap.le
  rw [average, shift_zero, amount, single_order
    (h.mass_integrable H measurable_snd measurable_zero hr sampling_time ha)
    (h.part_integrable H measurable_snd measurable_zero hr sampling_time ha)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hz := (Cap.localized_center n ρ z).self_of_nhds
  have hh := SmoothTest.compact (Cap.localized_smooth n hρ.1 z) (Cap.localized_compact n ρ z)
  simp only [h.response z _ hh hz, part_integral K ε n hρ.1, massAt, Pi.zero_apply,
    integral_mul_const, speed_integral n hρ.1]

theorem annular_limit (h : Representation F d (s ^ (-(d/2))) ε C K m) (n : ℝ) :
    Tendsto (fun ρ => Cap.annular F d s ε n ρ) (𝓝[>] (0 : ℝ))
      (𝓝 (s ^ (3/2 : ℝ) * average K m ε n 0 0)) := by
  refine ((h.regularization_limit n).const_mul (s ^ (3/2 : ℝ))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ρ hρ
  rw [h.average_regularized n hρ, Cap.annular]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
