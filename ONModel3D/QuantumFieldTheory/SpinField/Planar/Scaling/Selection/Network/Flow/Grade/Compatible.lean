module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Direction

/-! The normalization by the detector at the upper width commutes with projecting a strongly priced response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Filter Module Joint Joint.Arc
open Letter.Period Letter.Period.Magnetic
open Direction (width width_le)
open scoped Topology

variable {κ τ : Type} {F : Frame κ} {H : Frame τ} {o : F.Tables} {p : H.Tables}
    (t : Gain H p) {r : ℕ} {ρ K ρ' K' β : ℝ} {w : Wide} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H) (measurable_cost F H)
      (Joint.base F H o p) 0 w.val ρ K)
    (S : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H) (measurable_cost F H)
      (Joint.base F H o t.sheet) 0 w.val ρ' K') (hw : 0 < w.val)
    {P : Space F H → (Fin r → ℝ) →L[ℝ] E} {J : (Fin r → ℝ) ≃L[ℝ] E}
    (e : Basis (Fin r) ℝ E) (hβ : 0 < β) (hb : β ≤ 1)
    (hp : AnalyticAt ℝ P (Joint.base F H o p (w.val*β)))
    (hj : P (Joint.base F H o p (w.val*β)) = J.toContinuousLinearMap)

theorem detector (hp : AnalyticAt ℝ P (Joint.base F H o p (w.val*β))) :
    AnalyticAt ℝ (P ∘ t.project F) (Joint.base F H o t.sheet (w.val*β)) :=
  hp.comp_of_eq ((t.project F).analyticAt _) (t.project_base o _)

theorem detector_base (hj : P (Joint.base F H o p (w.val*β)) = J.toContinuousLinearMap) :
    (P ∘ t.project F) (Joint.base F H o t.sheet (w.val*β)) = J.toContinuousLinearMap := by
  rw [Function.comp_apply,t.project_base,hj]

local notation "d" => Letter.Period.Magnetic.insertion (R.rescale hw) e hβ hb hp hj
local notation "d'" => Letter.Period.Magnetic.insertion (S.rescale hw) e hβ hb
  (t.detector hp) (t.detector_base hj)

set_option maxHeartbeats 900000 in
theorem compatible (h : ∀ u v, 0 ≤ u → u < v → v ≤ w.val →
    ∀ x ∈ Metric.ball (Joint.base F H o t.sheet u) ρ', ∀ g,
      t.project F (S.map u v x g) = R.map u v (t.project F x) g) :
    Compatible d' d (t.project F) := by
  refine ⟨t.project_injective F,fun k => t.project_base o _,?_,?_⟩
  · intro k x
    rw [relax_eq,relax_eq]
    exact t.project_widen (band_lt hw hβ hb k).le _
  intro k i
  let u := (Joint.Arc.band w hβ hb (k+1)).val
  let v := (Joint.Arc.band w hβ hb k).val
  have hu : u ≤ w.val*β := band_le hβ hb _
  have hv : v ≤ w.val := (band_le hβ hb _).trans (mul_le_of_le_one_right hw.le hb)
  have hl := Response.scaled (hc := cost_nonneg F H) (hm := measurable_cost F H) hw
    (mul_le_of_le_one_left hβ.le (width_le (k+1)))
  filter_upwards [Metric.ball_mem_nhds (Joint.base F H o t.sheet u) S.radius] with x hx
  let L := Table.relax (fun y => w.val * cost F H y)
    (fun y => mul_nonneg hw.le (cost_nonneg F H y)) ((measurable_cost F H).const_mul _)
    (width (k+1)*β) β
  have he : t.project F (L x) = L (t.project F x) := by
    unfold L
    rw [hl]
    exact t.project_widen hu x
  change t.project F (S.map u v x (Chart.back J (P (t.project F (L x))) (e i))) =
    R.map u v (t.project F x) (Chart.back J (P (L (t.project F x))) (e i))
  rw [he]
  exact h u v (band_pos hw hβ hb _).le (band_lt hw hβ hb k) hv _ hx _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
