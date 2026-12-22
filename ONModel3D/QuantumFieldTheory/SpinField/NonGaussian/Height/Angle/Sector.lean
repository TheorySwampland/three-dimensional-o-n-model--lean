module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polar sectors used to sweep the admissible directions in
`non-gaussianity/sectorstep/angle.md`. The angular measure has the
normalization of Lebesgue measure in three dimensions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle

open MeasureTheory Set Metric
open scoped ENNReal

abbrev Space := OrderedPhase.Newton.Space
abbrev Direction := OrderedPhase.Newton.Sphere
abbrev area := (volume : Measure Space).toSphere
def unitVolume : ℝ := volume.real (ball (0 : Space) 1)

theorem norm_direction (u : Direction) : ‖(u : Space)‖ = 1 :=
  OrderedPhase.Newton.norm_coe u

theorem unitVolume_pos : 0 < unitVolume :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem volume_ball (z : Space) {r : ℝ} (hr : 0 < r) :
    volume.real (ball z r) = r ^ 3 * unitVolume := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Space, OrderedPhase.Newton.Space, finrank_euclideanSpace, Fintype.card_fin]
  rfl

theorem area_univ : area.real univ = 3 * unitVolume := by
  rw [Measure.toSphere_real_apply_univ]
  simp only [Space, OrderedPhase.Newton.Space, finrank_euclideanSpace, Fintype.card_fin,
    Nat.cast_ofNat, unitVolume]

/-- The radial interval is half-open. Its width is charged only once. -/
def sector (z : Space) (a b : ℝ) (S : Set Direction) : Set Space :=
  {x | ∃ u ∈ S, ∃ t ∈ Ico a b, x - z = t • (u : Space)}

variable {z x : Space} {a b : ℝ} {S : Set Direction}

theorem mem_sector (ha : 0 < a) (hx : x ∈ sector z a b S) :
    dist x z ∈ Ico a b := by
  obtain ⟨u, _, t, ht, he⟩ := hx
  rwa [dist_eq_norm_sub, he, norm_smul, norm_direction, mul_one, Real.norm_of_nonneg
    (ha.le.trans ht.1)]

theorem sector_subset_ball (ha : 0 < a) : sector z a b S ⊆ ball z b :=
  fun _ hx => mem_ball.mpr (mem_sector ha hx).2

theorem sector_finite (ha : 0 < a) : volume (sector z a b S) ≠ ∞ :=
  measure_ne_top_of_subset (sector_subset_ball ha) measure_ball_lt_top.ne

private theorem sector_eq (z : Space) (S : Set Direction) (a b : Ioi (0 : ℝ)) :
    sector z a b S = (fun x => x + -z) ⁻¹'
      (Subtype.val '' (homeomorphUnitSphereProd Space ⁻¹' (S ×ˢ Ico a b))) := by
  ext x
  constructor
  · rintro ⟨u, hu, t, ht, he⟩
    let r : Ioi (0 : ℝ) := ⟨t, lt_of_lt_of_le a.property ht.1⟩
    refine ⟨(homeomorphUnitSphereProd Space).symm (u, r), ?_, ?_⟩
    · rw [mem_preimage, Homeomorph.apply_symm_apply]
      exact ⟨hu, ht⟩
    · rw [homeomorphUnitSphereProd_symm_apply_coe]
      change t • (u : Space) = x + -z
      rw [← sub_eq_add_neg, he]
  · rintro ⟨y, hy, he⟩
    let p := homeomorphUnitSphereProd Space y
    refine ⟨p.1, hy.1, p.2, hy.2, ?_⟩
    change (y : Space) = x + -z at he
    rw [sub_eq_add_neg, ← he, ← homeomorphUnitSphereProd_symm_apply_coe Space p]
    simp only [p, Homeomorph.symm_apply_apply]

theorem measurableSet_sector (z : Space) (ha : 0 < a) (hb : 0 < b)
    (hS : MeasurableSet S) : MeasurableSet (sector z a b S) := by
  rw [sector_eq z S ⟨a, ha⟩ ⟨b, hb⟩]
  refine MeasurableSet.preimage ?_ (measurable_id.add_const _)
  apply (MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).measurableSet_image'
  exact (hS.prod measurableSet_Ico).preimage (homeomorphUnitSphereProd Space).measurable

private theorem radial_volume (a b : Ioi (0 : ℝ)) (hab : a ≤ b) :
    (Measure.volumeIoiPow 2).real (Ico a b) = (b.val ^ 3 - a.val ^ 3) / 3 := by
  have he : Ico a b = Iio b \ Iio a := by
    ext r
    simp only [mem_Ico, mem_sdiff, mem_Iio, not_lt, and_comm]
  have hf : Measure.volumeIoiPow 2 (Iio b) ≠ ∞ := by
    rw [Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_ne_top
  have ha : 0 < a.val := a.property
  have hb : 0 < b.val := b.property
  rw [he, measureReal_sdiff (Iio_subset_Iio hab) measurableSet_Iio hf,
    measureReal_def, measureReal_def, Measure.volumeIoiPow_apply_Iio,
    Measure.volumeIoiPow_apply_Iio, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  norm_num
  ring

/-- Exact polar volume of a translated sector with positive inner radius. -/
theorem volume_sector (z : Space) (ha : 0 < a) (hab : a ≤ b) (hS : MeasurableSet S) :
    volume.real (sector z a b S) = area.real S * ((b ^ 3 - a ^ 3) / 3) := by
  let l : Ioi (0 : ℝ) := ⟨a, ha⟩
  let r : Ioi (0 : ℝ) := ⟨b, ha.trans_le hab⟩
  have hp := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have hm := hp.measure_preimage (hS.prod (measurableSet_Ico (a := l) (b := r))).nullMeasurableSet
  rw [comap_subtypeVal_apply (measurableSet_singleton _).compl] at hm
  rw [sector_eq z S l r, measureReal_def, measure_preimage_add_right, hm,
    ← measureReal_def, measureReal_prod_prod]
  have hd : Module.finrank ℝ Space - 1 = 2 := by
    simp [Space, OrderedPhase.Newton.Space]
  rw [hd, radial_volume l r hab]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle
end
