module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Draw
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Positivity

/-! Private errors add in variance for any finite selection of
sites. The estimate is pointwise in the hidden field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise

open Critical MeasureTheory Filter Reference
open UniqueCFT.Report (Law)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {h : ℝ} {n : ℕ}

open ProbabilityTheory
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {Ω : Type} [MeasurableSpace Ω] {U : Sensor Ω A} {ω : Ω}

variable {b : ℝ} {S : Finset Site} {w : Site → ℝ} {f : A → ℝ}

def estimate (S : Finset Site) (w : Site → ℝ) (f : A → ℝ) (y : Site → A) :=
  ∑ i ∈ S, w i * f (y i)

def predicted (U : Sensor Ω A) (S : Finset Site) (w : Site → ℝ) (f : A → ℝ) (ω : Ω) :=
  ∑ i ∈ S, w i * (U.read ω i).mean f

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem depends (S : Finset Site) (w : Site → ℝ) (f : A → ℝ) :
    DependsOn (estimate S w f) (S : Set Site) :=
  fun _ _ h => Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem square (U : Sensor Ω A) (ω : Ω)
    (hw : ∀ i ∈ S, |w i| ≤ b) (hf : ∀ a, |f a| ≤ 1) :
    (∫ y, (estimate S w f y - predicted U S w f ω)^2 ∂U.given ω) ≤ S.card * b^2 := by
  let H (i : Site) (y : Site → A) := w i * f (y i)
  have hm (i) : Measurable (H i) :=
    measurable_const.mul ((measurable_of_finite f).comp (measurable_pi_apply i))
  have hl (i) (hi : i ∈ S) (y : Site → A) : ‖H i y‖ ≤ b := by
    unfold H
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (hw i hi)
  have hp (i) (hi : i ∈ S) : MemLp (H i) 2 (U.given ω) :=
    MemLp.of_bound (hm i).aestronglyMeasurable b (.of_forall (hl i hi))
  have hs : Measurable (∑ i ∈ S, H i) := by
    have he : (∑ i ∈ S, H i) = (fun y => ∑ i ∈ S, H i y) := funext fun y => Finset.sum_apply y S H
    rw [he]
    exact Finset.measurable_sum _ fun i _ => hm i
  have hi : (S : Set Site).Pairwise (fun i j => IndepFun (H i) (H j) (U.given ω)) :=
    fun i _ j _ hij => ((independent U ω).indepFun hij).comp
      (measurable_of_finite (fun a => w i * f a)) (measurable_of_finite (fun a => w j * f a))
  have hmean (i) : (∫ y, H i y ∂U.given ω) = w i * (U.read ω i).mean f := by
    unfold H
    rw [integral_const_mul,given_mean]
  calc
    _ = variance (∑ i ∈ S, H i) (U.given ω) := by
      rw [variance_eq_integral hs.aemeasurable]
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ (fun i hi => (hp i hi).integrable (by norm_num))]
      simp only [hmean]
      rfl
    _ = ∑ i ∈ S, variance (H i) (U.given ω) := IndepFun.variance_sum hp hi
    _ ≤ ∑ _i ∈ S, b^2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine (variance_le_expectation_sq (hm i).aestronglyMeasurable).trans ?_
      have hsq (y : Site → A) : H i y ^ 2 ≤ b^2 := by
        rw [← sq_abs (H i y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hl i hi y) 2
      simp only [Pi.pow_apply]
      simpa only [integral_const,probReal_univ,one_smul] using
        integral_mono (hp i hi).integrable_sq (integrable_const (μ := U.given ω) (b^2)) hsq
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise
