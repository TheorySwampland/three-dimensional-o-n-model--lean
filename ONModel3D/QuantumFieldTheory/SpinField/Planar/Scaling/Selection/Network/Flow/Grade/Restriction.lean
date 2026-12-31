module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Joint

/-! Passing back to the ordinary response gives compatibility on each narrower ball, with one radius common to all widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Joint
open Chart (Majorant)

variable {κ κ' : Type} {F : Frame κ} {H : Frame κ'} {o : F.Tables} {p : H.Tables}
    (t : Gain H p)

variable {t} {ι ι' : Type}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype κ'] [MeasurableSpace κ'] [DiscreteMeasurableSpace κ'] [Nonempty κ']
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype ι'] [MeasurableSpace ι'] [DiscreteMeasurableSpace ι']
    {N : Tuning κ} {M : Tuning κ'} {r : ℕ} {V W : Family → ℝ}
    (s : F.Solvable ι N r o V) {q : H.Solvable ι' M r p W}
    (d : Reading t q.response)
    (b : Wide) (C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ)

def Projects (a : ℝ) : Prop :=
  ∀ (u v : ℝ), 0 ≤ u → u < v → v ≤ b.val → ∀ x ∈ Metric.ball (Joint.base F H o t.sheet u) a,
    ∀ g, t.project F (driven s d b C u v x g) = field s q b C u v (t.project F x) g

theorem projects : ∃ a > (0:ℝ), Projects s d b C a := by
  obtain ⟨a,ha,h⟩ := d.radius
  refine ⟨a,ha,fun u v hu huv hv x hx g => ?_⟩
  let w : Wide := ⟨u,hu,huv.le.trans (hv.trans b.le_one)⟩
  have hr : right x ∈ Metric.ball (H.slice t.sheet w.width) a := by
    rw [Metric.mem_ball,dist_eq_norm] at hx ⊢
    have hh := (right_le (x - Joint.base F H o t.sheet u)).trans_lt hx
    simp only [map_sub,Joint.base,right_pair] at hh
    exact hh
  rw [driven_apply,field_apply,t.project_widen (huv.le.trans hv),t.project_left,t.project_right]
  apply Joint.ext
  · rw [t.project_left,left_pair,left_pair]
  rw [t.project_right,right_pair,right_pair]
  exact (h w v huv _ hr _).trans (DFunLike.congr_fun (q.flow_eq w huv _).symm _)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype κ'] [MeasurableSpace κ'] [DiscreteMeasurableSpace κ'] [Nonempty κ'] in
theorem smaller {u v a : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    {x : Space F H} (hx : x ∈ Metric.ball (Joint.base F H o t.sheet u) a)
    (ho : Steady F.cost F.period_pos o V) (hp : Steady H.cost H.period_pos p W) :
    widen F H u v x ∈ Metric.ball (Joint.base F H o t.sheet v) a := by
  rw [Metric.mem_ball,dist_eq_norm] at hx ⊢
  rw [← Joint.reference F H o t.sheet ho (t.steady hp) hu huv hv,← map_sub]
  exact ((widen F H u v).le_opNorm _).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) (Table.contract _ _ _ _ _)).trans_lt hx)

set_option maxHeartbeats 900000 in
theorem exists_driven (hc : AnalyticAt ℝ C (Joint.base F H o p b.val)) :
    ∃ (ρ K : ℝ) (R : Response (Fin r → ℝ) (cost F H) (cost_nonneg F H)
      (measurable_cost F H) (Joint.base F H o t.sheet) 0 b.val ρ K),
        0 ≤ K ∧ R.map = driven s d b C ∧ Projects s d b C ρ := by
  obtain ⟨a,_,P,_,hP⟩ := Joint.exists_response s q b C hc
  obtain ⟨l,hl,h⟩ := projects s d b C
  obtain ⟨z,hz,K,hK,hb⟩ := driven_bound s d b C hc
  let ρ := min z (min l a)
  have hρ : 0 < ρ := lt_min hz (lt_min hl P.radius)
  have hp : Projects s d b C ρ := fun u v hu huv hv x hx =>
    h u v hu huv hv x (Metric.ball_subset_ball ((min_le_right z _).trans (min_le_left _ _)) hx)
  refine ⟨ρ,K,{
    map := driven s d b C
    radius := hρ
    reference := fun _ _ hu huv hv => Joint.reference F H o t.sheet s.steady
      (t.steady q.steady) hu huv (hv.trans b.le_one)
    bound := ?_
    restrict := ?_ },hK,rfl,hp⟩
  · intro u v hu huv hv
    obtain ⟨hm,hn⟩ := hb ⟨u,hu,huv.le.trans (hv.trans b.le_one)⟩ v (huv.le.trans hv) huv
    exact ⟨majorant_shrink hm hρ (min_le_left _ _),hn⟩
  intro u u' v v' hu huu hu' huv hvv hv' x hx
  have hx' := smaller hu huu (hu'.le.trans (hv'.trans b.le_one)) hx s.steady q.steady
  have he := P.restrict u u' v v' hu huu hu' huv hvv hv' (t.project F x)
    (Metric.ball_subset_ball ((min_le_right z _).trans (min_le_right _ _)) (t.project_ball hx))
  rw [hP] at he
  apply ContinuousLinearMap.ext
  intro g
  apply t.project_injective F
  change t.project F (widen F H v v' (driven s d b C u v x g)) =
    t.project F (driven s d b C u' v' (widen F H u u' x) g)
  rw [t.project_widen hvv,hp u v hu huv (hvv.trans hv') x hx,
    hp u' v' (hu.trans huu) hu' hv' _ hx',t.project_widen huu]
  exact DFunLike.congr_fun he g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
