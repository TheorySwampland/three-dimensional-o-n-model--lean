module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Posterior.Site
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bayes
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Noise
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Noise costs for the true two-component Gaussian reading.
The quadratic majorant has exactly three times the standard deviation
as its expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Channel

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian PhaseDiagram
open LayerBridge.Exterior (read continuous_read)
open scoped InnerProductSpace

open StatisticalMechanics.FixedCenter.Five

abbrev Vector := Fin 2 → ℝ
abbrev Space := Field × Vector

def signal (i : Site) (σ : Field) : Vector := (σ i).val.ofLp

def data (i : Site) (t : ℝ) (p : Space) : Space := (p.1, Heat.read (signal i) t p)

abbrev joint (ν : State) := ν.toMeasure.prod (Heat.noise (Fin 2))

def cost (i : Site) (t : ℝ) (p : Space) : ℝ :=
  t + (∑ j, (signal i p.1 j - p.2 j) ^ 2) / t

variable (ν : State) (i : Site) {t : ℝ}

theorem continuous_signal : Continuous (signal i) := by
  unfold signal
  fun_prop

theorem measurable_data (t : ℝ) : Measurable (data i t) :=
  measurable_fst.prodMk (Heat.measurable_read (continuous_signal i).measurable t)

theorem continuous_cost (t : ℝ) : Continuous (cost i t) := by
  have hs := continuous_signal i
  unfold cost
  fun_prop

theorem near (ht : 0 < t) (σ : Field) (z : Vector) :
    ‖(σ i).val - (WithLp.toLp 2 z : SpinSpace 2)‖ ≤ cost i t (σ, z) := by
  let u := (σ i).val - (WithLp.toLp 2 z : SpinSpace 2)
  have he : cost i t (σ, z) = t + ‖u‖ ^ 2 / t := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [he]
  change ‖u‖ ≤ _
  apply (sub_le_iff_le_add').mp
  rw [le_div_iff₀ ht]
  nlinarith [sq_nonneg (‖u‖ - t), sq_nonneg t]

theorem cost_compare (ht : 0 < t) (σ τ : Field) (z : Vector) :
    ‖(σ i).val - (τ i).val‖ ≤ cost i t (σ, z) + cost i t (τ, z) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (WithLp.toLp 2 z : SpinSpace 2) _).trans
  rw [norm_sub_rev _ (τ i).val]
  exact add_le_add (near i ht σ z) (near i ht τ z)

theorem cost_data (ht : 0 < t) (p : Space) :
    cost i t (data i t p) = t + t * ∑ j, (p.2 j) ^ 2 := by
  have h (a b : ℝ) : (a - (a + t * b)) ^ 2 = t ^ 2 * b ^ 2 := by ring
  unfold cost data Heat.read
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, ← Finset.mul_sum]
  exact congrArg (t + ·) ((div_eq_iff ht.ne').mpr (by ring))

theorem noise_cost (ht : 0 < t) :
    Integrable (fun p => cost i t (data i t p)) (joint ν) ∧
    (∫ p, cost i t (data i t p) ∂joint ν) = 3 * t := by
  have hi (j : Fin 2) : Integrable (fun p : Space => (p.2 j) ^ 2) (joint ν) :=
    (Heat.integrable_noise_sq j).comp_snd ν.toMeasure
  simp only [cost_data i ht]
  have hs : Integrable (fun p : Space => ∑ j, (p.2 j) ^ 2) (joint ν) :=
    integrable_finsetSum _ fun j _ => hi j
  refine ⟨(integrable_const _).add (hs.const_mul t), ?_⟩
  rw [integral_add (integrable_const _) (hs.const_mul t), integral_const_mul,
    integral_finsetSum _ (fun j _ => hi j)]
  have he (j : Fin 2) : (∫ p : Space, (p.2 j) ^ 2 ∂joint ν) = 1 := by
    rw [joint, integral_fun_snd (fun y : Vector => (y j) ^ 2), Heat.integral_noise_sq, probReal_univ, one_smul]
  simp only [integral_const, probReal_univ, one_smul, he, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

def mean (t : ℝ) (f : Space → ℝ) (p : Space) : ℝ :=
  let y := Heat.read (signal i) t p
  ∫ σ, f (σ, y) ∂Heat.post ν.toMeasure (signal i) t y

/-- Bayes averaging under the actual noisy joint law. -/
theorem lift (ht : 0 < t) {f : Space → ℝ} (hf : Measurable f)
    (hi : Integrable (fun p => f (data i t p)) (joint ν)) :
    Integrable (mean ν i t f) (joint ν) ∧
      (∫ p, mean ν i t f p ∂joint ν) = ∫ p, f (data i t p) ∂joint ν := by
  have hs := (continuous_signal i).measurable
  have hm := Heat.measurable_read hs t
  have he := Heat.integrable_integral_post (μ := ν.toMeasure) hs ht hf hi
  constructor
  · exact (integrable_map_measure he.aestronglyMeasurable hm.aemeasurable).mp he
  · exact (integral_map hm.aemeasurable he.aestronglyMeasurable).symm.trans
      (Heat.integral_read_eq_integral_post hs ht hf hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Channel
end
