module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Cell
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! An integrable envelope on bounded sets excludes a contact term in the magnetic profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume

open Filter MeasureTheory QFTInfra.Foundation Threshold Spatial
open Long.Profile (Selected)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Charge.Tail (radius)
open NearLeg (cast_radius)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Point 2}
    {i m r R : ℕ} {x : Site} {a C t η : ℝ}

def major (C : ℝ) (X : Point 2) := 1 + C / ‖X‖^2

theorem integrable_major (C t : ℝ) :
    IntegrableOn (major C) (Metric.ball (0:Point 2) t) := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have hi : IntegrableOn (fun X : Point 2 => (‖X‖^2)⁻¹) (Metric.ball 0 t) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by omega)
      (by rw [hd]; norm_num)
    · filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity),one_mul,Real.rpow_neg (norm_nonneg _)]
      simp
    exact ((continuous_id.norm.pow 2).measurable.inv).aestronglyMeasurable
  change IntegrableOn (fun X => 1+C/‖X‖^2) (Metric.ball (0:Point 2) t)
  simp only [div_eq_mul_inv]
  exact (integrableOn_const measure_ball_lt_top.ne).add (hi.const_mul _)

theorem avoid (t : ℝ) : ∀ᵐ X : Point 2, ‖X‖ ≠ t := by
  have he : ∀ᵐ X : Point 2, X ∉ Metric.sphere 0 t := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0:Point 2) t
  simpa only [Metric.mem_sphere,dist_zero_right] using he

theorem off : ∀ᵐ X : Point 2, X ≠ 0 := by simpa using avoid 0

theorem measurable [f.NeBot] (h : Limit.Joint ν η f v) (b : Pair.Mode) :
    Measurable (Pair.profile ν f v b) :=
  measurable_of_continuousOn_compl_singleton 0 (Pair.continuous h b)

theorem dominates (h : Limit.Joint ν η f v) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in f,
      ∀ X : Point 2, X ≠ 0 → |density ν (v a) X| ≤ major C X := by
  obtain ⟨C,hC,he⟩ := bound h.free hη
  exact ⟨C,hC,(h.grows.eventually he).mp (h.selected.mono fun _ hr h₁ => h₁ hr)⟩

theorem integrable_profile [f.NeBot] (h : Limit.Joint ν η f v) (hη : 0 ≤ η) (t : ℝ) :
    IntegrableOn (Pair.profile ν f v .magnetic) (Metric.ball 0 t) := by
  obtain ⟨C,_,he⟩ := dominates h hη
  apply (integrable_major C t).mono' (measurable h .magnetic).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae off] with X hx
  rw [Real.norm_eq_abs]
  exact le_of_tendsto (approx h hx).abs (he.mono fun _ ha => ha X hx)

def mass (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α)
    (v : α → ℕ) (t : ℝ) :=
  ∫ X in Metric.ball 0 t, Pair.profile ν f v .magnetic X

theorem mass_pos [f.NeBot] (h : Limit.Joint ν η f v) (hη : 0 ≤ η) (ht : 0 < t) :
    0 < mass ν f v t := by
  have he : 0 ≤ᵐ[volume] Pair.profile ν f v .magnetic :=
    off.mono fun _ hx => (Pair.profile_pos h .magnetic hx).le
  rw [mass,setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae he) (integrable_profile h hη t)]
  have hm : Function.support (Pair.profile ν f v .magnetic) =ᵐ[volume] Set.univ := by
    filter_upwards [off] with X hx
    exact iff_of_true (Pair.profile_pos h .magnetic hx).ne' (Set.mem_univ X)
  have ht' := measure_congr (hm.inter (show Metric.ball (0:Point 2) t =ᵐ[volume] Metric.ball 0 t from .rfl))
  rw [ht',Set.univ_inter]
  exact Metric.isOpen_ball.measure_pos _ ⟨0,Metric.mem_ball_self ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume
end
