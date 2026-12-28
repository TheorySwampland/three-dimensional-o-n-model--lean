module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Light
import Mathlib.MeasureTheory.Group.Prod

/-! The same bound works on every compact product of test supports,
with a single exceptional null set independent of the tube parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary

open Critical MeasureTheory Filter Set QFTInfra.Foundation
open UniqueCFT.Diamond (minkowski)

variable {Δ c : ℝ} {f g : RealTest}

theorem away_pair : ∀ᵐ p : Point 2 × Point 2, minkowski (p.1 - p.2) (p.1 - p.2) ≠ 0 :=
  (measurePreserving_prod_sub_swap volume volume).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae away)

theorem locallyIntegrable_pair (hΔ : 0 ≤ Δ) (hd : Δ < 1) :
    LocallyIntegrable (fun p : Point 2 × Point 2 => singular Δ (p.1 - p.2)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hB := hK.image continuous_snd
  have hA : IsCompact ((fun p : Point 2 × Point 2 => p.1 - p.2) '' K) :=
    hK.image (continuous_fst.sub continuous_snd)
  have hb := (integrable_indicator_iff hB.measurableSet).mpr
    (integrableOn_const (μ := volume) (C := (1 : ℝ)) hB.measure_lt_top.ne)
  have ha := (integrable_indicator_iff hA.measurableSet).mpr
    ((locallyIntegrable hΔ hd).integrableOn_isCompact hA)
  have hp := (measurePreserving_prod_sub_swap volume volume).integrable_comp_of_integrable (hb.mul_prod ha)
  refine hp.integrableOn.congr_fun ?_ hK.measurableSet
  intro p hp
  dsimp only [Function.comp_apply]
  rw [indicator_of_mem (mem_image_of_mem Prod.snd hp), one_mul,
    indicator_of_mem (mem_image_of_mem (fun p : Point 2 × Point 2 => p.1 - p.2) hp)]

def bound (Δ c : ℝ) (f g : RealTest) (p : Point 2 × Point 2) : ℝ :=
  |c| * |f p.1| * |g p.2| * singular Δ (p.1 - p.2)

theorem bound_integrable (hΔ : 0 ≤ Δ) (hd : Δ < 1) (c : ℝ)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    Integrable (bound Δ c f g) := by
  let A := fun p : Point 2 × Point 2 => |c| * |f p.1| * |g p.2|
  have ha : HasCompactSupport A := by
    refine HasCompactSupport.of_support_subset_isCompact (IsCompact.prod hf hg) ?_
    intro p hp
    have hn : |c| * |f p.1| * |g p.2| ≠ 0 := hp
    exact ⟨subset_tsupport f (show f p.1 ≠ 0 from abs_ne_zero.mp
      (right_ne_zero_of_mul (left_ne_zero_of_mul hn))),
      subset_tsupport g (show g p.2 ≠ 0 from abs_ne_zero.mp (right_ne_zero_of_mul hn))⟩
  exact (locallyIntegrable_pair hΔ hd).integrable_smul_left_of_hasCompactSupport
    (show Continuous A by unfold A; fun_prop) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
end
