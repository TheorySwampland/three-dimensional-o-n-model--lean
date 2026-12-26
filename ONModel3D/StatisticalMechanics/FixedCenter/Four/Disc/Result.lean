module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Direction
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Distance

/-! Joint Gaussian comparison on a single center after applying
the lift in an arbitrary rotated frame and undoing the rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc

open MeasureTheory
open scoped ENNReal

variable {β C δ : ℝ}

theorem map_lift (hβ : 0 < β) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : δ*C^2 ≤ 1)
    (θ : ℝ) (neg : Bool) :
    (Fill.row β).map (lift C δ θ neg) ≤ ENNReal.ofReal (cost β) • Fill.row β := by
  have hm := measurable_rotate (-θ)
  have ht := measurable_rotate θ
  have hb := measurable_bump C δ neg
  rw [show lift C δ θ neg = rotate (-θ) ∘ bump C δ neg ∘ rotate θ by rfl,
    ← Measure.map_map hm (hb.comp ht), ← Measure.map_map hb ht, (rotate_preserving hβ θ).map_eq]
  exact (Measure.map_mono (map_bump hβ hd hd' hs neg) hm).trans_eq
    ((Measure.map_smul _ hm.aemeasurable).trans (by rw [(rotate_preserving hβ (-θ)).map_eq]))

theorem lintegral_lift (hβ : 0 < β) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : δ*C^2 ≤ 1)
    (θ : ℝ) (neg : Bool) {f : (Bool → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f (lift C δ θ neg q) ∂Fill.row β) ≤
      ENNReal.ofReal (cost β) * ∫⁻ q, f q ∂Fill.row β := by
  rw [← lintegral_map hf (measurable_lift _ _ _ _)]
  exact (lintegral_mono' (map_lift hβ hd hd' hs θ neg) (le_refl f)).trans_eq
    (lintegral_smul_measure _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc
end
