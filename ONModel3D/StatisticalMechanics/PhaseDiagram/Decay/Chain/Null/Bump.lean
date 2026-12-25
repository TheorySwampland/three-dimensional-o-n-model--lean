module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Potential

/-! The difference of a point label and its small sampled collar has a potential which is
negligible beyond a plane, item 5 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le point_sub point_apply abs_apply_le norm_point_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {δ γ d Λ ε : ℝ} {u : Space} {L : ℕ}

theorem collar_ball (hδ : 0 < δ) (h : ‖u‖ + 2 * δ < L) :
    tsupport (fun x => collar δ (x - u)) ⊆ ball 0 L := fun x hx => by
  have h1 := collar_region hδ u hx
  rw [mem_closedBall,dist_eq_norm] at h1
  rw [mem_ball_zero_iff]
  linarith [norm_le_norm_sub_add x u]

theorem exists_collar_bound (hδ : 0 < δ) (u : Space) : ∃ K : ℝ, 0 < K ∧
    ∀ x, |collar δ (x - u)| ≤ K := by
  obtain ⟨K,hK⟩ := (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall u (3 / 2 * δ))
    fun x hx => collar_region hδ u (subset_closure hx)).exists_bound_of_continuous
      (continuous_collar hδ u)
  exact ⟨|K| + 1,by positivity,fun x => (hK x).trans (by linarith [le_abs_self K])⟩

/-- The point label minus the sampled collar. -/
def bump (δ : ℝ) (u : Space) (L R : ℕ) : Site →₀ ℝ :=
  Finsupp.single (corner R u) 1 - sample R L fun x => collar δ (x - u)

theorem potential_bump (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hK : Tensor.IsNewtonian i j ν fun n => n) (hδ : 0 < δ) (hL : ‖u‖ + 2 * δ < L) {b : Fin 3}
    (hd : u b + 3 / 2 * δ < d) (Λ : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ z : Site, ‖z‖ ≤ Λ * R → d * R ≤ z b →
      |potential i j ν (bump δ u L R) z| ≤ ε * axial i j ν R := by
  obtain ⟨L',hL'⟩ := exists_nat_ge (max Λ (max L 1))
  have h1 : Λ ≤ L' := (le_max_left _ _).trans hL'
  have h2 : (L:ℝ) ≤ L' := (le_max_left _ _).trans ((le_max_right _ _).trans hL')
  have h3 : (1:ℝ) ≤ L' := (le_max_right _ _).trans ((le_max_right _ _).trans hL')
  let f : Space → ℝ := fun x => collar δ (x - u)
  let γ := d - (u b + 3 / 2 * δ)
  have hγ : 0 < γ := sub_pos.mpr hd
  have hs : tsupport f ⊆ ball 0 L := collar_ball hδ hL
  have hs' : tsupport f ⊆ ball 0 L' := hs.trans (ball_subset_ball h2)
  obtain ⟨K,hK0,hKf⟩ := exists_collar_bound hδ u
  have hx (x : Space) (hx : ‖x - u‖ ≤ 3 / 2 * δ) : x b ≤ u b + 3 / 2 * δ := by
    have := (abs_le.mp ((abs_apply_le (x - u) b).trans hx)).2
    rw [PiLp.sub_apply] at this
    linarith
  have hf (x : Space) (h0 : f x ≠ 0) : ‖x - u‖ ≤ 3 / 2 * δ :=
    not_lt.mp fun h => h0 (collar_zero hδ h)
  have hlow (x y : Space) (hx : x b ≤ u b + 3 / 2 * δ) (hy : d ≤ y b) : γ ≤ ‖x - y‖ := by
    have := (abs_le.mp (abs_apply_le (x - y) b)).1
    rw [PiLp.sub_apply] at this
    simp only [γ]
    linarith
  let F (y x : Space) : ℝ := f x * (max γ ‖x - y‖)⁻¹
  let I (y : Space) : ℝ := (max γ ‖y - u‖)⁻¹
  have hm (y x : Space) : 0 < max γ ‖x - y‖ := lt_max_of_lt_left hγ
  let Y : Set Space := {y | d ≤ y b} ∩ closedBall 0 (2 * L')
  have hY : IsCompact Y := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const (by fun_prop))
  have hyu (y : Space) (hy : d ≤ y b) : 3 / 2 * δ < ‖y - u‖ := by
    have := (abs_le.mp (abs_apply_le (y - u) b)).2
    rw [PiLp.sub_apply] at this
    linarith
  have hyu' (y : Space) (hy : d ≤ y b) : γ ≤ ‖y - u‖ := by
    rw [norm_sub_rev]
    exact hlow u y (by linarith) hy
  have h4 := Tensor.family_sum (F := F) (I := I) (L := L') (M := K * γ⁻¹) (Y := Y)
    (((continuous_collar hδ u).comp continuous_snd).mul ((continuous_const.max
      (continuous_snd.sub continuous_fst).norm).inv₀ fun p => (hm p.1 p.2).ne'))
    (fun y x => by
      rw [abs_mul,abs_of_pos (inv_pos.mpr (hm y x))]
      exact mul_le_mul (hKf x) (inv_anti₀ hγ (le_max_left _ _)) (inv_pos.mpr (hm y x)).le hK0.le)
    (fun y x hx => by
      have h5 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx.not_gt (mem_ball_zero_iff.mp (hs' h))
      simp only [F,h5,zero_mul]) hY
    ((continuous_const.max (continuous_shift_norm u)).inv₀ fun y => (hm u y).ne')
    (fun y hy => by
      simp only [F,I,max_eq_right (hyu' y hy.1)]
      exact collar_pair hδ hγ (hyu y hy.1) fun x hx' => hlow x y (hx x hx') hy.1)
    (ε := ε / 4) (by positivity)
  have h5 := Tensor.row_newton (k := b) (e := -1) (c := -(u b + 3 / 2 * δ)) (c' := -d) (f := f)
    (L := L') (Growth.profile h hij) hK tendsto_id hK0 hKf (by exact_mod_cast h3) (.inr rfl)
    (fun x h0 => by have := hx x (hf x h0); push_cast; linarith) (by linarith)
    (ε := ε / 4) (by positivity)
  obtain ⟨R₀,hR₀⟩ := exists_nat_ge (max (2 / δ) (8 / (γ ^ 2 * ε)))
  filter_upwards [h4,h5,hK γ (5 * L') (ε / 4) hγ (by positivity),eventually_ge_atTop R₀,
    eventually_ge_atTop 1] with R h4 h5 h6 hR hR1 z hz hzb
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hRR : max (2 / δ) (8 / (γ ^ 2 * ε)) ≤ (R:ℝ) := hR₀.trans (by exact_mod_cast hR)
  have h7 : 2 / (R:ℝ) ≤ δ := by
    have := (le_max_left _ _).trans hRR
    rw [div_le_iff₀ hδ] at this
    rw [div_le_iff₀ hR']
    linarith
  have h8 : 2 / (R:ℝ) * (γ⁻¹ * γ⁻¹) ≤ ε / 4 := by
    have := (le_max_right _ _).trans hRR
    rw [div_le_iff₀ (by positivity)] at this
    rw [← mul_inv,← div_eq_mul_inv,div_div,div_le_iff₀ (by positivity)]
    nlinarith
  have ha := (Growth.profile h hij).pos R
  have hzbox : z ∈ box (L' * R) := mem_box (by
    push_cast
    exact hz.trans (mul_le_mul_of_nonneg_right h1 hR'.le))
  have hzn := norm_point_le hR1 hzbox
  have hzd : d ≤ point R z b := by
    rw [point_apply,le_div_iff₀ hR']
    exact hzb
  have hc := norm_corner_le hR1 u
  have hcb : point R (corner R u) b ≤ u b + 3 / 2 * δ := hx _ (by linarith)
  have hun : ‖u‖ ≤ L' := by linarith
  have h9 := h6 (z - corner R u) (by
      rw [point_sub,norm_sub_rev]
      exact hlow _ _ hcb hzd) (by
      rw [point_sub]
      have h10 := norm_sub_le (point R z) (point R (corner R u))
      have h11 := norm_le_norm_sub_add (point R (corner R u)) u
      have h12 : 2 / (R:ℝ) ≤ 2 := div_le_self two_pos.le (by exact_mod_cast hR1)
      linarith)
  have h10 : |‖point R (z - corner R u)‖⁻¹ - ‖point R z - u‖⁻¹| ≤ ε / 4 := by
    have h11 := hlow _ _ hcb hzd
    rw [norm_sub_rev,← point_sub] at h11
    have h12 := hyu' _ hzd
    refine (inv_norm_sub (norm_pos_iff.mp (hγ.trans_le h11)) (norm_pos_iff.mp (hγ.trans_le h12))).trans
      (le_trans ?_ h8)
    rw [point_sub,sub_sub_sub_cancel_left,norm_sub_rev]
    rw [point_sub] at h11
    gcongr
  have h11 := h4 (point R z) ⟨hzd,mem_closedBall_zero_iff.mpr hzn⟩
  have h12 := h5 z hzbox (by push_cast; linarith)
  have h13 : ∑ x ∈ box (L' * R), f (point R x) * ‖point R x - point R z‖⁻¹ =
      ∑ x ∈ box (L' * R), F (point R z) (point R x) := Finset.sum_congr rfl fun x _ => by
    by_cases h0 : f (point R x) = 0
    · simp only [F,h0,zero_mul]
    · simp only [F,max_eq_right (hlow _ _ (hx _ (hf _ h0)) hzd)]
  have h14 : potential i j ν (bump δ u L R) z = charge i j 1 ν (z - corner R u) -
      (∑ x ∈ box (L' * R), f (point R x) * charge i j 1 ν (z - x)) / (R:ℝ) ^ 3 := by
    rw [potential,bump,Finsupp.sum_sub_index (by intros; ring),Finsupp.sum_single_index (by ring),
      one_mul,sample_box hR1 hs hs',sample_sum _ fun x => by rw [zero_mul],Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
  rw [h13] at h12
  simp only [I,max_eq_right (hyu' _ hzd)] at h11
  set g := axial i j ν R
  set S := ∑ x ∈ box (L' * R), f (point R x) * charge i j 1 ν (z - x)
  set S' := ∑ x ∈ box (L' * R), F (point R z) (point R x)
  set t := ‖point R z - u‖⁻¹
  set c := charge i j 1 ν (z - corner R u)
  have hr3 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
  have h15 : |c / g - t| ≤ ε / 2 := by
    refine (abs_sub_le _ _ _).trans ((add_le_add h9 h10).trans_eq (by ring))
  have h16 : c - S / (R:ℝ) ^ 3 = g * (c / g - t) - (g * (S' - (R:ℝ) ^ 3 * t) + (S - g * S')) /
      (R:ℝ) ^ 3 := by
    field_simp
    ring
  rw [h14,h16]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos ha,abs_div,abs_of_pos hr3]
  have h17 : |g * (S' - (R:ℝ) ^ 3 * t) + (S - g * S')| / (R:ℝ) ^ 3 ≤ ε / 2 * g := by
    rw [div_le_iff₀ hr3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos ha]
    have := mul_le_mul_of_nonneg_left h11 ha.le
    linarith
  have h18 := mul_le_mul_of_nonneg_left h15 ha.le
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
