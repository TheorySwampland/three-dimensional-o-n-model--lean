module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Unit

/-! Initial estimates for the test in each state and the resulting
sufficient comparison of its residual mirrors. -/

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


theorem test_high (b : Base ν S hS p) :
    ∃ B > (0:ℝ), ∀ᶠ k in atTop, ∀ β μ, Row β μ →
      high β 128 (test ν S p μ k) (pitch k) ≤ B * Unit.p ν (pitch k) := by
  obtain ⟨A,hA,h⟩ := local_bound b
  refine ⟨4*A,by positivity,?_⟩
  filter_upwards [h] with k hk β μ hμ
  let F := gain ν S p k • pulse k
  let c := ∫ τ, F τ ∂μ.toMeasure
  have hc : Continuous F := (pulse_continuous k).const_smul _
  have hmean : |c| ≤ A := by
    have ha := (expect_reader hμ (pitch k)).wall (by omega : pitch k ≤ pitch k+1) hc
    unfold c
    rw [← ha]
    simpa only [probReal_univ,mul_one,Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
        (f := Detect.gibbsAverage β (box (pitch k-1)) F) (C := A)
        (.of_forall fun τ => (Real.norm_eq_abs _).trans_le (hk β μ hμ τ))
  have hf : high β 128 F (pitch k) ≤ A := by
    refine le_of_pow_le_pow_left₀ (by decide : 128 ≠ 0) hA.le ?_
    rw [high_pow _ (by decide : 0 < 128)]
    refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      (integrable_const (A^128)) (.of_forall fun τ => ?_)).trans_eq (by simp)
    exact pow_le_pow_left₀ (abs_nonneg _) (hk β μ hμ τ) 128
  have he : test ν S p μ k = Unit.p ν (pitch k) • (F - fun _ => c) := by
    funext σ
    simp only [F,c,test,atom,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,integral_const_mul]
    ring
  have hh := high_sub hc (continuous_const (y := c)) hA.le hf
    (Ground.high_plain β (pitch k) (by decide) hA.le (fun _ => hmean))
  rw [he,Ground.high_smul _ _ (by decide),abs_of_nonneg (Unit.p_nonneg ..),mul_comm]
  exact mul_le_mul_of_nonneg_right hh (Unit.p_nonneg ..)

theorem test_price (b : Base ν S hS p)
    (h : high betaChi 128 (test ν S p ν k) (pitch k) ≤ B * Unit.p ν (pitch k)) :
    Scalar.size ν (pitch k) (test ν S p ν k) ≤ B := by
  have hc := test_continuous ν S p ν k
  rw [Scalar.size,Heated.Insertion.Axis.prediction_critical hc.measurable,
    div_le_iff₀ (Unit.p_pos b.free _)]
  exact (Truncate.prediction_le_high _ _ (by decide : 0 < 128) hc).trans h

theorem replace (b : Base ν S hS p) (he : Budget.Eliminates ν) :
    ∃ A > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ k in atTop,
      ∀ R n : ℕ, pitch k ≤ n → (pitch k:ℝ) ≤ δ*R →
      ∀ μ, Row (temperature betaChi (Unit.T ν) n 1) μ →
      (∀ a : ℝ, |a| ≤ A → ∀ s : ℕ, 32*pitch k ≤ s → s ≤ R →
        mirror μ (remove μ a (test ν S p μ k)) s ≤
          mirror ν (remove ν a (test ν S p ν k)) s + δ * Unit.p ν R) →
      ∃ a : ℝ, |a| ≤ A ∧ high (temperature betaChi (Unit.T ν) n 1) 128
        (remove μ a (test ν S p μ k)) R ≤ ε * Unit.p ν R := by
  obtain ⟨B,hB,hb⟩ := test_high b
  obtain ⟨Q,hQ,hq⟩ := Ground.high_bond b
  obtain ⟨A,hA,ha⟩ := transfer b he (show 0 < max B Q from lt_max_of_lt_left hB)
  refine ⟨A,hA,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,k₀,ht⟩ := ha ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hb,pitch_late.eventually_ge_atTop k₀] with k h h₀ R n hn hr μ hμ
  have hC := test_price b (h betaChi ν (Heated.Insertion.Axis.critical_row b.free))
  have hn' := (pitch_pos k).trans_le hn
  have hb' := hq n hn' 1 ⟨zero_le_one,le_rfl⟩ μ hμ 0 _ (pitch_pos k)
  rw [Heated.Insertion.Difference.frozen,min_eq_left hn] at hb'
  exact ht _ _ hμ _ _ h₀ hr _ _ (test_scalar ν S p k) (hC.trans (le_max_left ..))
    (test_continuous ..) (dependsOn_box_mono (Nat.div_le_self _ _) (test_depends ..))
    ((h _ _ hμ).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Unit.p_nonneg ..)))
    (hb'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Unit.p_nonneg ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
