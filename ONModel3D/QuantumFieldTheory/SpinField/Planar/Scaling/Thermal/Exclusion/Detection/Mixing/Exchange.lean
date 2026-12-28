module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Swap

/-! Transfer a symmetry, or a quantitative bound on its error, from
the spin preparation to every inspection of the two-color bond table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Delete.Bond (chance chance_measurable chance_nonneg chance_le)
open Wall (vacuum)

def error (p : Wall.Pair) : ℝ :=
  ∫ σ, |p.source (turn σ) - p.source σ| ∂vacuum

theorem exchange_error (p : Wall.Pair) (t L : ℕ) :
    |(source p).real (three t L 0) - (source p).real (three t L 1)| ≤ error p := by
  let J : LatticeBond → ℝ := fun _ => betaChi
  let q := chance J (three t L 1)
  have hp : Continuous p.source := (p.X * p.Y).continuous
  have hq : Measurable q := chance_measurable J (local_three _ _ _).measurable
  have hb (σ) : ‖q σ‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (chance_nonneg _ _ _)]
    exact chance_le ..
  have hi (f : SpinConfiguration 2 → ℝ) (hf : Continuous f) :
      Integrable (fun σ => f σ * q σ) vacuum :=
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_bdd
      hq.aestronglyMeasurable (.of_forall hb)
  have ht : Continuous (fun σ => p.source (turn σ)) := hp.comp turn.continuous
  rw [source_real p (local_three _ _ _).measurable,source_real p (local_three _ _ _).measurable,
    ← turn_preserving.integral_comp turn.measurableEmbedding
      (fun σ => p.source σ * chance J (three t L 0) σ)]
  simp only [chance_turn]
  rw [← integral_sub (hi _ ht) (hi _ hp)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hi _ ht).sub (hi _ hp)).abs
    ((ht.sub hp).abs.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_)
  intro σ
  change |p.source (turn σ) * q σ - p.source σ * q σ| ≤ |p.source (turn σ) - p.source σ|
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hb σ)

theorem exchange_eq (p : Wall.Pair) (h : ∀ σ, p.source (turn σ) = p.source σ) (t L : ℕ) :
    (source p).real (three t L 0) = (source p).real (three t L 1) := by
  have he : error p = 0 := by simp [error,h]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((exchange_error p t L).trans_eq he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Inspection

open Mixing

variable (r : Inspection) {p : Wall.Pair}

theorem exchange_of_error (h : error p ≤ 1/8) (j : ℕ) : r.Exchange (source p) j :=
  (exchange_error p _ _).trans h

theorem exchange (h : ∀ σ, p.source (turn σ) = p.source σ) (j : ℕ) :
    r.Exchange (source p) j := by
  simp only [Exchange,event,exchange_eq p h,sub_self,abs_zero]
  norm_num

theorem exchange_averaged (p : Wall.Pair) (j : ℕ) :
    r.Exchange (source (averaged p)) j :=
  r.exchange (averaged_invariant p) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Inspection
