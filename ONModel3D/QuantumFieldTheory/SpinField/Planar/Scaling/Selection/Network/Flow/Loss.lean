module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The response satisfies all conditions of the abstract package. Its values
are given by the formula of the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter Chart
open Critical (Spacing)
open scoped Topology

namespace Frame.Solvable

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Family → ℝ} (s : F.Solvable ι N r o V)

open scoped Classical in
/-- The response between two widths. -/
def flow (u v : ℝ) (x : Table.Map F.Tone) : (Fin r → ℝ) →L[ℝ] Table.Map F.Tone :=
  if h : (0 ≤ u ∧ u ≤ 1) ∧ u < v then
    F.emit r ⟨u,h.1⟩ h.2 (s.response.map (F.put o u x)) else 0

theorem flow_eq (u : Wide) {v : ℝ} (h : u.val < v) (x : Table.Map F.Tone) :
    s.flow u.val v x = F.emit r u h (s.response.map (F.put o u.width x)) :=
  dite_eq_left (⟨u.property,h⟩ : (0 ≤ u.val ∧ u.val ≤ 1) ∧ u.val < v)

/-- The formula of the response in terms of the values of diagrams. -/
theorem flow_form (u : Wide) {v : ℝ} (h : u.val < v) (x : Table.Map F.Tone) (g : Fin r → ℝ)
    (t : F.Tone) (hT : ∀ u' p, s.response.map (F.put o u.width x) (u',p) * s.response.weight.level u' p =
      s.response.form (value F.cost F.period_pos (F.put o u.width x) u'.width) p) :
    load F.ratio.val F.cost v t.val.val * s.flow u.val v x g t = ∑ l, g l *
      s.response.form (value F.cost F.period_pos (F.put o u.width x) u.width) (t.val.val,l) := by
  rw [s.flow_eq u h,F.emit_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hT u (t.val.val,l)]
  have hw : s.response.weight.level u (t.val.val,l) =
      load F.ratio.val F.cost v t.val.val * F.damp u.val v t := by
    have h₁ : s.response.weight.level u (t.val.val,l) =
        load F.ratio.val F.cost u.val t.val.val * F.size t := by
      change (_ * expense F.ratio.val t.val.val.2) * Real.exp (u.val * expense F.ratio.val t.val.val.2) = _
      unfold load size
      exact mul_right_comm _ _ _
    rw [h₁,← F.load_tone u.val v t]
    unfold damp
    ring
  rw [hw]
  ring

/-- The response of the magnetic table with one loss of width. -/
theorem exists_response : ∃ (ρ K : ℝ) (R : Response (Fin r → ℝ) F.size F.size_nonneg F.measurable_tone
    (F.slice o) 0 1 ρ K), 0 ≤ K ∧ R.map = s.flow ∧
      ∀ (u : Wide) (x : Table.Map F.Tone), x ∈ Metric.ball (F.slice o u.width) ρ → ∀ u' p,
        s.response.map (F.put o u.width x) (u',p) * s.response.weight.level u' p =
          s.response.form (value F.cost F.period_pos (F.put o u.width x) u'.width) p := by
  obtain ⟨ρ₁,hρ₁,K₁,hK⟩ := exists_majorant s.response.analytic
  obtain ⟨ρ₂,hρ₂,he⟩ := Metric.eventually_nhds_iff_ball.mp s.response.eval
  let ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hK₁ : 0 ≤ K₁ := by
    obtain ⟨p,_,hp⟩ := hK
    exact (norm_nonneg (p 1)).trans (by simpa using hp 0)
  let K₂ := max K₁ ‖s.response.map o‖
  have hK₂ : 0 ≤ K₂ := hK₁.trans (le_max_left _ _)
  have hform (u : Wide) (x : Table.Map F.Tone) (hx : x ∈ Metric.ball (F.slice o u.width) ρ) :=
    he (F.put o u.width x) (by
      rw [mem_ball_iff_norm] at hx ⊢
      exact (F.put_distance o _ x).trans_lt (hx.trans_le (min_le_right _ _)))
  have hslice (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
      F.widen u v (F.slice o u) = F.slice o v :=
    F.slice_widen s.steady ⟨u,hu,huv.trans hv⟩ ⟨v,hu.trans huv,hv⟩ huv
  refine ⟨ρ,r*K₂,{
    map := s.flow
    radius := hρ
    reference := hslice
    bound := fun u v hu huv hv => ?_
    restrict := fun u u' v v' hu huu hu' huv hvv hv' x hx => ?_ },by positivity,rfl,hform⟩
  · let u₀ : Wide := ⟨u,hu,huv.le.trans hv⟩
    have hd := sub_pos.mpr huv
    have hfun : s.flow u v = fun x => F.emit r u₀ huv (s.response.map (o + F.inject u (x - F.slice o u))) :=
      funext fun x => s.flow_eq u₀ huv x
    have hem := F.emit_norm (r := r) u₀ huv
    have hr : ‖F.emit r u₀ huv‖ * K₂ ≤ r*K₂/(v-u) :=
      (mul_le_mul_of_nonneg_right hem hK₂).trans_eq (by
        change (r:ℝ)/(v-u)*K₂ = _
        ring)
    constructor
    · rw [hfun]
      have h₁ := majorant_affine (majorant_shrink hK hρ (min_le_left _ _)) hρ (F.inject u)
        (F.inject_norm u) (x₀ := F.slice o u)
      exact majorant_mono (majorant_map (majorant_mono h₁ (le_max_left K₁ ‖s.response.map o‖)) hρ
        (F.emit r u₀ huv)) hr
    · rw [hfun]
      change ‖F.emit r u₀ huv (s.response.map (o + F.inject u (F.slice o u - F.slice o u)))‖ ≤ _
      rw [sub_self,map_zero,add_zero]
      exact (((F.emit r u₀ huv).le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (norm_nonneg _))).trans hr
  · let u₀ : Wide := ⟨u,hu,(huu.trans (hu'.le.trans hv'))⟩
    let u₁ : Wide := ⟨u',hu.trans huu,hu'.le.trans hv'⟩
    have hx' : F.widen u u' x ∈ Metric.ball (F.slice o u') ρ := by
      rw [mem_ball_iff_norm] at hx ⊢
      rw [← hslice u u' hu huu (hu'.le.trans hv'),← map_sub]
      refine lt_of_le_of_lt ?_ hx
      exact ((F.widen u u').le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (Table.contract _ _ _ _ _))
    ext g t
    have hl := (load_pos F.ratio.property F.cost_pos v' t.val.val).ne'
    refine mul_left_cancel₀ hl ?_
    have h₁ := s.flow_form u₀ huv x g t (hform u₀ x hx)
    have h₂ := s.flow_form u₁ hu' (F.widen u u' x) g t (hform u₁ _ hx')
    rw [F.value_put s.steady u₀ u₁ huu x] at h₁
    change load _ _ v' _ * Table.relax F.size F.size_nonneg F.measurable_tone v v'
      (s.flow u v x g) t = load _ _ v' _ * s.flow u' v' _ g t
    rw [Table.relax_apply_of_le _ _ _ hvv,← mul_assoc,F.load_tone]
    exact h₁.trans h₂.symm

end Frame.Solvable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
