module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Transport

/-! Normalization of the two genuine wall readings. The unnormalized
mass is exactly the geometric factor times the source pairing at every
lattice step. In particular neither prediction has to be divided by a
possibly vanishing first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped ENNReal Topology

def nearScale (B K : ℕ) (d : ℝ) := (Ring.inner B K / (4 * B : ℝ)) ^ d
def farScale (B : ℕ) (d : ℝ) := ((4 * B : ℝ) ^ d)⁻¹

theorem scale_eq (B K : ℕ) (d : ℝ) : nearScale B K d * farScale B d = weight B K d := by
  unfold nearScale farScale weight Ring.inner
  symm
  rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]

namespace Pair

variable (p : Pair) {Ω : Type*} {B K n : ℕ} {d : ℝ}

/-- The events come from the same auxiliary experiment at both endpoints. -/
def trial (B K : ℕ) (d : ℝ) (E : Bool → Set Ω) (M : Bool × Bool → Set Ω) : Trial Ω where
  wall e σ := if e then farScale B d * p.back σ else nearScale B K d * p.front σ
  nonneg e σ := by
    split
    · exact mul_nonneg (by unfold farScale; positivity) (p.back_nonneg σ)
    · exact mul_nonneg (by unfold nearScale Ring.inner; positivity) (p.front_nonneg σ)
  endpoint := E
  miss := M

variable {E : Bool → Set Ω} {M : Bool × Bool → Set Ω}

theorem measurable (e : Bool) : Measurable ((p.trial B K d E M).wall e) := by
  cases e
  · exact measurable_const.mul p.front.continuous.measurable
  · exact measurable_const.mul p.back_measurable

theorem depends (e : Bool) :
    DependsOn ((p.trial B K d E M).wall e) (rim (if e then p.D else p.A) : Set Site) := by
  cases e
  · exact fun _ _ h => congrArg (nearScale B K d * ·) (p.front_depends h)
  · exact fun _ _ h => congrArg (farScale B d * ·) (p.back_depends h)

theorem bounded (e : Bool) : ∃ C : ℝ, ∀ σ, ‖(p.trial B K d E M).wall e σ‖ ≤ C := by
  cases e
  · refine ⟨‖nearScale B K d‖ * ‖p.front‖, fun σ => (norm_mul _ _).trans_le ?_⟩
    exact mul_le_mul_of_nonneg_left (p.front.norm_coe_le_norm σ) (norm_nonneg _)
  · refine ⟨‖farScale B d‖ * ‖p.Y‖, fun σ => (norm_mul _ _).trans_le ?_⟩
    exact mul_le_mul_of_nonneg_left (p.back_bound σ) (norm_nonneg _)

theorem density (σ : SpinConfiguration 2) :
    (p.trial B K d E M).wall false σ * (p.trial B K d E M).wall true σ =
      weight B K d * p.product σ := by
  rw [← scale_eq]
  exact mul_mul_mul_comm _ _ _ _

variable [MeasurableSpace Ω] {spin : Ω → SpinConfiguration 2} {P : ProbabilityMeasure Ω}
    {κ : Kernel (SpinConfiguration 2) Ω}

theorem integrable_wall (hs : Measurable spin) (P : ProbabilityMeasure Ω) (e : Bool) :
    Integrable ((p.trial B K d E M).wall e ∘ spin) P.toMeasure := by
  obtain ⟨C, hC⟩ := p.bounded (B := B) (K := K) (d := d) (E := E) (M := M) e
  exact Integrable.of_bound ((p.measurable e).comp hs).aestronglyMeasurable C
    (.of_forall fun ω => hC (spin ω))

theorem finite (hs : Measurable spin) (P : ProbabilityMeasure Ω) :
    IsFiniteMeasure ((p.trial B K d E M).tilt spin P) := by
  obtain ⟨C, hC⟩ := p.bounded (B := B) (K := K) (d := d) (E := E) (M := M) true
  have hi := p.integrable_wall (B := B) (K := K) (d := d) (E := E) (M := M) hs P false
  exact isFiniteMeasure_withDensity_ofReal (hi.mul_bdd
    ((p.measurable true).comp hs).aestronglyMeasurable (.of_forall fun ω => hC (spin ω))).hasFiniteIntegral

theorem tilt_real (P : ProbabilityMeasure Ω) (S : Set Ω) :
    ((p.trial B K d E M).tilt spin P).real S = weight B K d *
      (P.toMeasure.withDensity (ENNReal.ofReal ∘ p.product ∘ spin)).real S := by
  have hw : 0 ≤ weight B K d := by unfold weight Ring.inner; positivity
  have he : (p.trial B K d E M).tilt spin P = ENNReal.ofReal (weight B K d) •
      P.toMeasure.withDensity (ENNReal.ofReal ∘ p.product ∘ spin) := by
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine congrArg P.toMeasure.withDensity (funext fun ω => ?_)
    exact (congrArg ENNReal.ofReal (p.density (E := E) (M := M) (spin ω))).trans
      (ENNReal.ofReal_mul hw)
  rw [he, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hw]
  rfl

theorem total_real (hs : Measurable spin) (hp : P.toMeasure.map spin = vacuum) :
    ((p.trial B K d E M).tilt spin P).real Set.univ =
      weight B K d * ∫ σ, p.source σ ∂vacuum := by
  rw [p.tilt_real, measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have he : (∫⁻ ω, (ENNReal.ofReal ∘ p.product ∘ spin) ω ∂P.toMeasure) =
      ∫⁻ σ, ENNReal.ofReal (p.product σ) ∂vacuum :=
    (lintegral_map p.product_measurable.ennreal_ofReal hs).symm.trans (by rw [hp])
  rw [he, ← integral_eq_lintegral_of_nonneg_ae (.of_forall p.product_nonneg)
    p.product_measurable.aestronglyMeasurable]
  exact congrArg (weight B K d * ·) p.total

theorem event_real (hs : Measurable spin) (hp : P.toMeasure = vacuum.bind κ)
    (hr : ∀ σ, ∀ᵐ ω ∂κ σ, spin ω = σ) {S : Set Ω} (hS : MeasurableSet S)
    (hd : DependsOn (fun σ => κ σ S) p.region) :
    ((p.trial B K d E M).tilt spin P).real S =
      weight B K d * (p.original spin P).real S := by
  rw [p.tilt_real, measureReal_def, measureReal_def, p.event hs hp hr hS hd]

end Pair
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
