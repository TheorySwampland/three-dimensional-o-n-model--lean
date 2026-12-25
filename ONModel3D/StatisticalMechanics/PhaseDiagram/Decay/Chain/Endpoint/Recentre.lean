module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Posed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Center

/-! Moving the middle point of a word to the origin. The other points move by the lattice point
of the middle one, so the word is the same. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {m p q : Space} {ε : ℝ} {L R : ℕ}

/-- The lattice point of `p`. -/
def node (R : ℕ) (p : Space) : Space := point R (corner R p)

theorem node_near (hR : 1 ≤ R) (p : Space) : ‖p - node R p‖ ≤ 2 / R := by
  rw [norm_sub_rev]
  exact norm_corner_le hR p

theorem point_neg (R : ℕ) (z : Site) : point R (-z) = -point R z := by
  ext l
  simp [Tensor.point_apply,neg_div]

theorem corner_node (hR : 1 ≤ R) (p : Space) : corner R (p - node R p) = corner R (0 : Space) := by
  rw [node,sub_eq_add_neg,← point_neg,corner_add hR,neg_add_cancel,corner_zero]

theorem fork_corner {p p' : Space} (h : corner R p = corner R p') (q q' : Space) :
    fork i j ν L ε R p q q' = fork i j ν L ε R p' q q' := by
  simp only [fork,read,List.map_cons,Piece.atom,h]

private theorem size_room (hL : 4 * ‖p‖ + 3 * ε < L) (hL' : 4 * ‖q‖ + 3 * ε < L) (hR : 1 ≤ R)
    (h : 2 / (R:ℝ) ≤ ε / 2) : ‖q - node R p‖ + 2 * ε < L := by
  have h1 := norm_sub_le q (node R p)
  have h2 := node_near hR p
  have h3 := norm_le_norm_add_norm_sub' (node R p) p
  rw [norm_sub_rev] at h3
  have h4 := norm_nonneg p
  have h5 := norm_nonneg q
  linarith

theorem fork_node (h : Threshold.BoundaryState β ν) (hε : 0 < ε) (hR : 1 ≤ R)
    (hr : 2 / (R:ℝ) ≤ ε / 2) (hm : 4 * ‖m‖ + 3 * ε < L) (hp : 4 * ‖p‖ + 3 * ε < L)
    (hq : 4 * ‖q‖ + 3 * ε < L) :
    fork i j ν L ε R m p q = fork i j ν L ε R 0 (p - node R m) (q - node R m) := by
  have h1 := fork_translate (i := i) (j := j) h.stationary hR hε (-corner R m) m (q := p) (q' := q)
    (by linarith [norm_nonneg p]) (by rw [point_neg,← sub_eq_add_neg]; exact size_room hm hp hR hr)
    (by linarith [norm_nonneg q]) (by rw [point_neg,← sub_eq_add_neg]; exact size_room hm hq hR hr)
  simp only [point_neg,← sub_eq_add_neg] at h1
  rw [← h1]
  exact fork_corner (corner_node hR m) _ _

private theorem ratio_limit {d : ℝ} {D : ℕ → ℝ} {F : ℕ → ℝ} {C : ℝ} (hd : d ≠ 0)
    (hD : Tendsto D atTop (𝓝 d)) (hF : ∀ᶠ R in atTop, |d * F R| ≤ C) :
    Tendsto (fun R => d * F R - D R * F R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R => 1 - D R / d) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).sub (hD.div_const d)
    rwa [div_self hd,sub_self] at this
  refine (tendsto_mul_zero hF h1).congr fun R => ?_
  field_simp

theorem half_small (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop, 1 ≤ R ∧ 2 / (R:ℝ) ≤ ε / 2 :=
  (eventually_ge_atTop 1).and ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually_le_const
    (by positivity))

theorem node_limit (p : Space) : Tendsto (fun R => node R p) atTop (𝓝 p) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  filter_upwards [eventually_ge_atTop 1] with R hR
  exact norm_corner_le hR p

theorem sweep_node (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hε : 0 < ε) (hF : Posed L ε [m,p,q]) : Tendsto (fun R => sweep i j ν L ε R m p q -
      sweep i j ν L ε R 0 (p - node R m) (q - node R m)) atTop (𝓝 0) := by
  obtain ⟨C,-,h1⟩ := posed_fork h hij hf
  have h2 := h1 m p q ε L hε hF
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF
  obtain ⟨⟨l1,l2,l3⟩,⟨⟨-,h3⟩,-,h4⟩,-,h5⟩ := hF
  have hd : ‖m - p‖ * ‖m - q‖ ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  have hD : Tendsto (fun R => ‖(0:Space) - (p - node R m)‖ * ‖(0:Space) - (q - node R m)‖) atTop
      (𝓝 (‖m - p‖ * ‖m - q‖)) := by
    have h6 (p : Space) : Tendsto (fun R => ‖(0:Space) - (p - node R m)‖) atTop (𝓝 ‖m - p‖) := by
      have := ((node_limit m).sub_const p).norm
      exact this.congr fun R => by rw [zero_sub,neg_sub]
    exact (h6 p).mul (h6 q)
  refine (ratio_limit (C := C) (F := fun R => fork i j ν L ε R m p q / (8 * coefficient i j ν R ^ 3)) hd hD
    (h2.mono fun R hR => ?_)).congr' ?_
  · rw [← mul_div_assoc]
    exact hR
  · filter_upwards [half_small hε] with R hR
    rw [sweep,sweep,← fork_node h hε hR.1 hR.2 l1 l2 l3]
    ring

theorem sway_node (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hε : 0 < ε) (hF : Posed L ε [p,q]) (hpq : 4 * ε < ‖p - q‖) :
    Tendsto (fun R => sway i j ν L ε R p q - sway i j ν L ε R 0 (q - node R p)) atTop (𝓝 0) := by
  obtain ⟨C,-,h1⟩ := posed_link h hij hf
  have h2 := h1 p q ε L hε hF
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF
  obtain ⟨⟨l1,l2⟩,h3,h4⟩ := hF
  have hd : ‖p - q‖ ≠ 0 := by linarith
  have hD : Tendsto (fun R => ‖(0:Space) - (q - node R p)‖) atTop (𝓝 ‖p - q‖) := by
    have := ((node_limit p).sub_const q).norm
    exact this.congr fun R => by rw [zero_sub,neg_sub]
  have h5 := ratio_limit (C := C) (F := fun R => link i j ν L ε R p q / (4 * coefficient i j ν R ^ 2)) hd hD
    (h2.mono fun R hR => by rw [← mul_div_assoc]; exact hR)
  have h6 : Tendsto (fun R => ‖(0:Space) - (q - node R p)‖ * ((link i j ν L ε R p q -
      link i j ν L ε R 0 (q - node R p)) / (4 * coefficient i j ν R ^ 2))) atTop (𝓝 0) := by
    have h7 : Tendsto (fun R => link i j ν L ε R p q - link i j ν L ε R 0 (q - node R p)) atTop
        (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [center_move (hf.bounded h hij) hε (p := 0) (q := q - p) (L := L)
        (by rwa [zero_sub,neg_sub]) (by rw [norm_zero]; linarith [norm_nonneg p])
        (by linarith [norm_sub_le q p,norm_nonneg p,norm_nonneg q]) (half_pos hη),half_small hε]
        with R h8 hR
      have h9 := h8 (p - node R p) (q - node R p) (corner_node hR.1 p) (by
        rw [sub_sub_sub_cancel_left]
        exact node_near hR.1 p)
      have h10 := link_translate (i := i) (j := j) h.stationary hR.1 hε (-corner R p) (p := p) (q := q)
        (by linarith [norm_nonneg p]) (by rw [point_neg,← sub_eq_add_neg]; exact size_room l1 l1 hR.1 hR.2)
        (by linarith [norm_nonneg q]) (by rw [point_neg,← sub_eq_add_neg]; exact size_room l1 l2 hR.1 hR.2)
      simp only [point_neg,← sub_eq_add_neg] at h10
      rw [Real.dist_eq,sub_zero,← h10]
      exact h9.trans_lt (half_lt_self hη)
    have h8 : ∀ᶠ R in atTop, |‖(0:Space) - (q - node R p)‖ / (4 * coefficient i j ν R ^ 2)| ≤
        (‖p - q‖ + 1) / (4 * A ^ 2) := by
      filter_upwards [hD.eventually_le_const (lt_add_one _),hp] with R h8 h9
      have hα := hA.trans_le h9.1
      rw [abs_of_nonneg (by positivity)]
      gcongr
      exact h9.1
    exact (tendsto_mul_zero h8 h7).congr fun R => by ring
  have h7 := h5.add h6
  rw [add_zero] at h7
  exact h7.congr fun R => by rw [sway,sway]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
