module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Observation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The density of inverse observation volumes is integrable on the opposite region, with a total bound independent of the cut radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Current.Multiple (norm_le_radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Carrier)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w u v : Flow.Family}
    {s q : Flow.Sphere} {a : Fin w.1} {x : Site} {X : Finset Site}
    {b r d D K : ℝ} {n k : ℕ} {i j : Item}
variable {y : Point 2} {m : Fin F.ends.count}

open MeasureTheory Set
open scoped ENNReal

def edgeMass (F : Frame κ) (T : Tuning κ) :=
  (extent F T * reduction F T)^3 * unitVolume

theorem edgeMass_pos (F : Frame κ) (T : Tuning κ) : 0 < edgeMass F T :=
  mul_pos (pow_pos (mul_pos (extent_pos _ _) (reduction_pos _ _)) _) unitVolume_pos

theorem edge_mass (F : Frame κ) (T : Tuning κ) (s : Flow.Sphere) (w : Flow.Family)
    (i : Fin F.ends.count) :
    let S := {y | ((w,s),y) ∈ Motor.opposite F T false i}
    IntegrableOn (fun _ => ((edgeUnit F T s).val^3)⁻¹) S ∧
      (∫ _ in S, ((edgeUnit F T s).val^3)⁻¹) ≤ edgeMass F T := by
  intro S
  let f : Point 2 → ℝ := fun _ => ((edgeUnit F T s).val^3)⁻¹
  have hm : MeasurableSet S := (Motor.measurableSet_opposite false i).preimage
    (measurable_const.prodMk measurable_id)
  have hg : 0 < (edgeUnit F T s).val := (edgeUnit F T s).property
  have hr : 0 < s.2.val := s.2.property
  have ht := mul_pos (extent_pos F T) (reduction_pos F T)
  have he : ∫⁻ y, ‖S.indicator f y‖ₑ ≤ ENNReal.ofReal (edgeMass F T) := by
    refine (local_volume (x := s.1) hr (pow_nonneg ht.le 3) one_pos
      (fun _ hy => ?_) (fun _ _ => ?_)).trans_eq ?_
    · rw [one_mul]
      exact hy.1
    · change ‖((edgeUnit F T s).val^3)⁻¹‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_pos (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),
        inv_mul_eq_div,div_le_iff₀ (by positivity),← mul_pow]
      exact pow_le_pow_left₀ hr.le (edge_large F T s) _
    rw [one_pow,mul_one]
    rfl
  have hf : Measurable (S.indicator f) := measurable_const.indicator hm
  have hh : Integrable (S.indicator f) :=
    ⟨hf.aestronglyMeasurable,he.trans_lt ENNReal.ofReal_lt_top⟩
  have hn : ∀ y, 0 ≤ S.indicator f y :=
    indicator_nonneg (fun _ _ => (inv_pos.mpr (pow_pos hg 3)).le)
  refine ⟨(integrable_indicator_iff hm).mp hh,?_⟩
  change (∫ y in S, f y) ≤ _
  rw [← integral_indicator hm,integral_eq_lintegral_of_nonneg_ae (.of_forall hn)
    hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (edgeMass_pos F T).le
    (by simpa only [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hn _)] using he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
