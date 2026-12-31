module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Field

/-! One analytic response on the disjoint union of the labels
for the two periods, compatible with every intermediate width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint

open Table (Map)
open Chart (Majorant)

variable {κ κ' : Type}

def cost (F : Frame κ) (H : Frame κ') := Sum.elim F.size H.size

theorem cost_nonneg (F : Frame κ) (H : Frame κ') : ∀ i, 0 ≤ cost F H i :=
  nonneg F.size_nonneg H.size_nonneg

theorem measurable_cost (F : Frame κ) (H : Frame κ') : Measurable (cost F H) :=
  F.measurable_tone.sumElim H.measurable_tone

variable {ι ι' : Type}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype κ'] [MeasurableSpace κ'] [DiscreteMeasurableSpace κ'] [Nonempty κ']
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype ι'] [MeasurableSpace ι'] [DiscreteMeasurableSpace ι']
    {F : Frame κ} {H : Frame κ'} {N : Tuning κ} {M : Tuning κ'}
    {r : ℕ} {o : F.Tables} {p : H.Tables} {V W : Family → ℝ}
    (s : F.Solvable ι N r o V) (t : H.Solvable ι' M r p W)
    (w : Wide) (C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ)

theorem exists_response (hc : AnalyticAt ℝ C (base F H o p w.val)) :
    ∃ (ρ K : ℝ) (R : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H)
      (measurable_cost F H) (base F H o p) 0 w.val ρ K), 0 ≤ K ∧ R.map = field s t w C := by
  obtain ⟨a,_,P,_,hP,_⟩ := s.exists_response
  obtain ⟨b,_,Q,_,hQ,_⟩ := t.exists_response
  obtain ⟨d,hd,K,hK,hb⟩ := bound s t w C hc
  let ρ := min d (min a b)
  have hρ : 0 < ρ := lt_min hd (lt_min P.radius Q.radius)
  refine ⟨ρ,K,{
    map := field s t w C
    radius := hρ
    reference := fun u v hu huv hv => reference F H o p s.steady t.steady hu huv (hv.trans w.le_one)
    bound := ?_
    restrict := ?_ },hK,rfl⟩
  · intro u v hu huv hv
    obtain ⟨hm,hn⟩ := hb ⟨u,hu,huv.le.trans (hv.trans w.le_one)⟩ v (huv.le.trans hv) huv
    exact ⟨majorant_shrink hm hρ (min_le_left _ _),hn⟩
  intro u u' v v' hu huu hu' huv hvv hv' x hx
  rw [Metric.mem_ball,dist_eq_norm] at hx
  have hx₀ : left x ∈ Metric.ball (F.slice o u) a := by
    rw [Metric.mem_ball,dist_eq_norm]
    have h := (left_le (x - base F H o p u)).trans_lt
      (hx.trans_le ((min_le_right d _).trans (min_le_left _ _)))
    simpa only [map_sub,base,left_pair] using h
  have hx₁ : right x ∈ Metric.ball (H.slice p u) b := by
    rw [Metric.mem_ball,dist_eq_norm]
    have h := (right_le (x - base F H o p u)).trans_lt
      (hx.trans_le ((min_le_right d _).trans (min_le_right _ _)))
    simpa only [map_sub,base,right_pair] using h
  have hp := P.restrict u u' v v' hu huu hu' huv hvv (hv'.trans w.le_one) (left x) hx₀
  have hq := Q.restrict u u' v v' hu huu hu' huv hvv (hv'.trans w.le_one) (right x) hx₁
  rw [hP] at hp
  rw [hQ] at hq
  apply ContinuousLinearMap.ext
  intro g
  change widen F H v v' (field s t w C u v x g) = field s t w C u' v' (widen F H u u' x) g
  rw [field_apply,field_apply,left_widen,right_widen,widen_comp F H huu (hu'.le.trans hv')]
  apply Joint.ext
  · rw [left_widen,left_pair,left_pair]
    exact DFunLike.congr_fun hp g
  · rw [right_widen,right_pair,right_pair]
    exact DFunLike.congr_fun hq _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint
end
