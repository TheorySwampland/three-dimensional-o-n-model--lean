module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Fourth

/-!
# Uniform integrability at each physical radius

The truncation level is chosen once, after the physical radius
and the requested error are fixed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Construction
open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {t s L : ℕ}
    {X H : Observable} {C a p : ℝ}

open Report

variable {n : ℕ → ℕ} {V : PointSource n} {u d : ℝ}

theorem TailControl.truncation (ht : TailControl ν a) (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (ha : 0 < a) (hp : p < a)
    (hV : V.Degree p) (hu : 0 < u) (hd : 0 < d) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop,
      let Y := gibbsAverage (box (⌊u * n j⌋₊ - 1)) (V.X j)
      (∫ σ, |Y σ - trim Y M σ| ∂ν.toMeasure) ≤ d := by
  obtain ⟨C, hC, hc⟩ := ht
  obtain ⟨v, B, hv, hB, _, he⟩ := hV.chooseStep hn ha hp hu 512
    (by positivity : 0 < 2 * C * C) hd (P := fun _ => True) (.of_forall fun _ => trivial)
  refine ⟨2 * (C * B) * C, by positivity, ?_⟩
  filter_upwards [he, (fraction_grows hn hv).eventually hc,
    (fraction_grows hn hv).eventually (eventually_gt_atTop 0)] with j hj hs hpos
  obtain ⟨hr, hf, hb, hl⟩ := hj
  obtain ⟨q, hcut, hloss⟩ := hs _ hf
  refine le_trans (hloss.trim_le hν hpos (by omega) hC.le hcut (V.bounded j)
    (dependsOn_box_mono hr (V.support j)) ?_) ?_
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hC.le) (by norm_num)) hC.le
  · refine le_trans (le_of_eq ?_) hl.le
    ring

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
