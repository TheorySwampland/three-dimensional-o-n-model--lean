module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Measurable
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Area
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic

/-! Absolute continuity is preserved when an open-box law is expressed
in the unbounded coordinates. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open MeasureTheory Set

variable {ι : Type*} [Fintype ι] {b : ℝ} {d : ι → ℝ} {μ : Measure (ι → ℝ)}

theorem map_encode_absolutelyContinuous (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hμ : μ ≪ volume) (hx : ∀ᵐ x ∂μ, x ∈ box d) : μ.map (encode b d) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hnull => ?_
  have h := (lipschitz_decode hb hd).hausdorffMeasure_image_le
    (d := Fintype.card ι) (by positivity) S
  rw [hausdorffMeasure_pi_real, hnull, mul_zero] at h
  have hv : ∀ᵐ x ∂μ, x ∉ decode b d '' S :=
    compl_mem_ae_iff.mpr (hμ (nonpos_iff_eq_zero.mp h))
  rw [Measure.map_apply (measurable_encode _ _) hS, ← compl_mem_ae_iff]
  filter_upwards [hx, hv] with x hbox hnot
  exact fun hx' => hnot ⟨_, hx', decode_encode hb hbox⟩

theorem map_decode_encode (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hx : ∀ᵐ x ∂μ, x ∈ box d) : (μ.map (encode b d)).map (decode b d) = μ := by
  rw [Measure.map_map (continuous_decode hb hd).measurable (measurable_encode _ _)]
  have he : decode b d ∘ encode b d =ᵐ[μ] id :=
    hx.mono fun _ h => decode_encode hb h
  rw [Measure.map_congr he, Measure.map_id]

theorem map_encode_decode (hb : 0 < b) (hd : ∀ i, 0 < d i) :
    (μ.map (decode b d)).map (encode b d) = μ := by
  rw [Measure.map_map (measurable_encode _ _) (continuous_decode hb hd).measurable,
    show encode b d ∘ decode b d = id from funext (encode_decode hb hd), Measure.map_id]

theorem continuous_weight (hb : 0 < b) (hd : ∀ i, 0 < d i) : Continuous (weight b d) :=
  continuous_finsetProd _ fun i _ => (continuous_speed hb (hd i)).comp (continuous_apply i)

theorem log_weight (hb : 0 < b) (hd : ∀ i, 0 < d i) (z : ι → ℝ) :
    Real.log (weight b d z) = ∑ i, Real.log (speed b (d i) (z i)) :=
  Real.log_prod fun i _ => (speed_pos hb (hd i) _).ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
