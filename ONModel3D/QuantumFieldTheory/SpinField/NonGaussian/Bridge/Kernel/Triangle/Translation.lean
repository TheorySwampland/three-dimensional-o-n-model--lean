module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Definition

/-! Recenter a pair with double charge at the origin on the fixed
ordinary endpoint, and invert the lattice. The transformed remote
endpoint is `x - b`, so its two-point denominator has to move too. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (betaChi_pos free_at_chi reflected)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

theorem fourPoint_origin_eq_visitMoment (ht : IsTranslationInvariant ν)
    (hc : Critical.HasCubicSymmetry ν) (x b : Site) :
    fourPoint ν 0 0 x b = visitMoment ν x (x - b) := by
  have hn := hc (Equiv.refl _) (fun _ => -1) (fun _ => Or.inr rfl)
  have he : signedPermutation (Equiv.refl _) (fun _ => -1) = (fun z : Site => -z) := by
    funext z i
    simp [signedPermutation]
  rw [he] at hn
  have hm := hn.comp (ht x)
  let F (σ : SpinConfiguration 2) := re (point (σ 0) * point (σ 0) / (point (σ x) * point (σ b)))
  have hf : Continuous F := continuous_re.comp (by fun_prop : Continuous
    (fun σ : SpinConfiguration 2 => point (σ 0) * point (σ 0) / (point (σ x) * point (σ b))))
  have hi := integral_map hm.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at hi
  simpa only [F, Function.comp_apply, neg_zero, add_zero, add_neg_cancel, sub_eq_add_neg,
    fourPoint, visitMoment, sq] using hi

/-- Reuse the same remote sequence for all fixed sites of a comparison.
Only the fixed displacement at the indicated site is needed here. -/
theorem IsVisit.tendsto_origin (hP : IsVisit betaChi P) {b : ℕ → Site}
    (hb : Tendsto b atTop cofinite) (x : Site)
    (hshift : Tendsto (fun n => spinTwoPoint (freeState betaChi) (b n + -x) /
      spinTwoPoint (freeState betaChi) (b n)) atTop (𝓝 1)) :
    Tendsto (fun n => fourPoint (freeState betaChi) 0 0 x (b n) /
      spinTwoPoint (freeState betaChi) (b n)) atTop (𝓝 (P x)) := by
  have hj : Function.Injective (fun a : Site => x - a) := fun _ _ h => sub_right_inj.mp h
  have ht := ((hP x).comp (hj.tendsto_cofinite.comp hb)).mul hshift
  rw [mul_one] at ht
  obtain ⟨hr,_,_⟩ := reflected free_at_chi
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  have he : spinTwoPoint (freeState betaChi) (b n + -x) =
      spinTwoPoint (freeState betaChi) (x - b n) := by
    rw [← sub_eq_add_neg, ← neg_sub x (b n), spinTwoPoint_neg hr.stationary]
  rw [he, div_mul_div_cancel₀ (spinTwoPoint_pos betaChi_pos _).ne',
    fourPoint_origin_eq_visitMoment hr.stationary hr.cubic]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
