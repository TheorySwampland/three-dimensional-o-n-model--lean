module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.LabelTurn

/-! The currents of two parallel bonds are bounded by the second charge at the
same distance, non-gaussianity/twoplane/current.md. Two label moves turn each
of the four means of the product of currents into the mean of both coordinates
at both sites, which is one eighth of the second charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
open QuantumFieldTheory.SpinField.Critical (HasPositiveSpinMoments IsSpinSymmetric)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField.Critical.Cut
  (cross current generator generator_current speed speed_apply speed_support sumCross
    fourCharge continuous_fourCharge integral_fourCharge)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- One bond of the single-spin score against the two rotated labels. -/
theorem score_le (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (a j : Fin N) (y : Site)
    (w : List (Site × Fin N)) {e : LatticeBond} (he : e ∈ incidentBonds {y}) :
    -(β * ∫ σ, read ((y,a) :: (y,j) :: w) σ * (Infrared.difference (speed {y}) e *
      ⟪(σ e.1).val,(generator a j).op (σ (target e)).val⟫_ℝ) ∂ν.toMeasure) ≤
        (1+β) * mean ν ((y,j) :: (y,j) :: w) := by
  have hp := (Threshold.signed_input h.pos h.zero h.stationary h.gibbs).2.2
  have hn : e.1 ≠ target e := fun hs => by
    have := congrFun hs e.2
    simp [target] at this
  let A := (e.1,a) :: (target e,a) :: (y,j) :: (y,j) :: w
  let B := (e.1,j) :: (target e,j) :: (y,a) :: (y,a) :: w
  have hs (σ : SpinConfiguration N) : read ((y,a) :: (y,j) :: w) σ *
      (Infrared.difference (speed {y}) e *
        ⟪(σ e.1).val,(generator a j).op (σ (target e)).val⟫_ℝ) = read B σ - read A σ := by
    rw [generator_current]
    simp only [Infrared.difference,speed_apply,Finset.mem_singleton,current,cross,A,B,read_cons]
    rcases mem_incident.mp he with h1 | h1
    · have h1 := Finset.mem_singleton.mp h1
      rw [ite_eq_left h1,ite_eq_right (h1 ▸ hn.symm),h1]
      ring
    · have h1 := Finset.mem_singleton.mp h1
      rw [ite_eq_right (h1 ▸ hn),ite_eq_left h1,h1]
      ring
  simp only [hs]
  rw [integral_sub (integrable_read ν B) (integrable_read ν A)]
  have hA := mean_link hN h e a ((y,j) :: (y,j) :: w)
  have hB := mul_nonneg h.pos.le (mean_nonneg hp B)
  change -(β * (mean ν B - mean ν A)) ≤ _
  change β * mean ν A ≤ _ at hA
  linarith

theorem square_le (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (a j : Fin N) (y : Site)
    (w : List (Site × Fin N)) :
    mean ν ((y,a) :: (y,a) :: w) ≤
      (1 + w.length + 6*(1+β)) * mean ν ((y,j) :: (y,j) :: w) := by
  have hp := (Threshold.signed_input h.pos h.zero h.stationary h.gibbs).2.2
  have hb := h.pos
  have hj := mean_nonneg hp ((y,j) :: (y,j) :: w)
  have ha := mean_nonneg hp ((y,a) :: (y,a) :: w)
  by_cases haj : a = j
  · subst haj
    exact le_mul_of_one_le_left hj (by have : (0:ℝ) ≤ w.length := Nat.cast_nonneg _; linarith)
  obtain ⟨D,q,r,hD,hq,hr,hd,he⟩ := turn_read haj y w
  let F := read ((y,a) :: (y,j) :: w)
  let G (σ : SpinConfiguration N) :=
    (1+q) * read ((y,j) :: (y,j) :: w) σ - (1+r) * read ((y,a) :: (y,a) :: w) σ
  have hG : Continuous G := (continuous_const.mul (continuous_read _)).sub
    (continuous_const.mul (continuous_read _))
  have hv := Infrared.gibbs_variation h.gibbs (generator a j) (speed {y})
    (continuous_read ((y,a) :: (y,j) :: w)) hG fun t σ => by
      simp only [read_cons]
      refine ((turn_label haj y y a t σ).mul ((turn_label haj y y j t σ).mul (hd t σ))).congr_deriv ?_
      have hs := he (turn a j y t σ)
      simp only [G,read_cons,Pi.mul_apply,↓reduceIte,ite_eq_right (Ne.symm haj)]
      linear_combination hs
  let S (e : LatticeBond) (σ : SpinConfiguration N) := F σ * (Infrared.difference (speed {y}) e *
    ⟪(σ e.1).val,(generator a j).op (σ (target e)).val⟫_ℝ)
  have hi (e : LatticeBond) : Integrable (S e) ν.toMeasure := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact (continuous_read _).mul (continuous_const.mul ((continuous_spin N e.1).inner
      ((generator a j).op.continuous.comp (continuous_spin N (target e)))))
  have hf (σ : SpinConfiguration N) : F σ * Infrared.score (generator a j) (speed {y}) σ =
      ∑ e ∈ incidentBonds {y}, S e σ := by
    rw [Infrared.score,speed_support,Finset.mul_sum]
  change ∫ σ, G σ ∂ν.toMeasure = β * ∫ σ, F σ * _ ∂ν.toMeasure at hv
  simp only [hf] at hv
  rw [integral_finsetSum _ fun e _ => hi e,
    integral_sub ((integrable_read ν _).const_mul _) ((integrable_read ν _).const_mul _),
    integral_const_mul,integral_const_mul,Finset.mul_sum] at hv
  have hm := Finset.sum_le_card_nsmul _ _ _ fun e he => score_le hN h a j y w he
  rw [Finset.sum_neg_distrib,nsmul_eq_mul] at hm
  have hc : ((incidentBonds {y}).card : ℝ) ≤ 6 := by
    exact_mod_cast XY.Current.Label.card_incident_le {y}
  have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg (by linarith : 0 ≤ 1+β) hj)
  have h2 := mul_le_mul_of_nonneg_right hq hj
  have h3 := mul_nonneg hr ha
  change (1+q) * mean ν ((y,j) :: (y,j) :: w) - (1+r) * mean ν ((y,a) :: (y,a) :: w) = _ at hv
  change -∑ e ∈ incidentBonds {y}, β * ∫ σ, S e σ ∂ν.toMeasure ≤ _ at hm
  linarith

/-- The cost of moving one label next to `n` others. -/
def cost (N : ℕ+) (β : ℝ) (n : ℕ) : ℝ := N * (2 + n + 6*(1+β)) * ((1+β)/β)

theorem move_le (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (R : ℕ) (j : Fin N)
    (w : List (Site × Fin N)) :
    mean ν ((axis (R+1),j) :: w) ≤ cost N β w.length * mean ν ((axis R,j) :: w) := by
  have hb := h.pos
  let v := (axis (R+1),j) :: w
  have hs : mean ν v = ∑ a : Fin N, mean ν ((axis R,a) :: (axis R,a) :: v) := by
    unfold mean
    rw [← integral_finsetSum _ fun a _ => integrable_read ν _]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    have hu : ∑ a : Fin N, (σ (axis R)).val a ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq,mem_sphere_zero_iff_norm.mp (σ (axis R)).property,one_pow]
    simp only [read_cons,← mul_assoc,← sq,← Finset.sum_mul,hu,one_mul]
  have h1 : mean ν v ≤ N * ((1 + v.length + 6*(1+β)) * mean ν ((axis R,j) :: (axis R,j) :: v)) := by
    rw [hs]
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => square_le hN h a j (axis R) v).trans_eq ?_
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have ht : target (axis R,0) = axis (R+1) := by
    simp only [target,axis,← Pi.single_add,Nat.cast_add,Nat.cast_one]
  have h2 := mean_link hN h (axis R,0) j ((axis R,j) :: w)
  rw [ht] at h2
  have hr : mean ν ((axis R,j) :: (axis (R+1),j) :: (axis R,j) :: w) =
      mean ν ((axis R,j) :: (axis R,j) :: v) := by
    unfold mean
    congr 1 with σ
    simp only [v,read_cons]
    ring
  change β * mean ν ((axis R,j) :: (axis (R+1),j) :: (axis R,j) :: w) ≤ _ at h2
  rw [hr,← le_div_iff₀' hb] at h2
  refine h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
    (by positivity)) (by positivity)).trans_eq ?_)
  simp only [cost,v,List.length_cons,Nat.cast_add,Nat.cast_one]
  ring

theorem charge_two (hs : IsSpinSymmetric ν) (h : i ≠ j) (x : Site) :
    charge i j 2 ν x = 8 * mean ν [(0,i),(0,j),(x,i),(x,j)] := by
  have hc : Integrable (fourCharge i j 0 0 x x) ν.toMeasure :=
    (continuous_fourCharge i j 0 0 x x).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : charge i j 2 ν x = ∫ σ, (fourCharge i j 0 0 x x σ).re ∂ν.toMeasure := by
    rw [charge]
    refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm hc).symm
    change _ = (∫ σ, fourCharge i j 0 0 x x σ ∂ν.toMeasure).re
    congr 2 with σ
    simp only [fourCharge]
    ring
  rw [he,integral_fourCharge hs h,mean,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [sumCross,cross,read_cons,read_nil]
  ring

/-- The currents of two bonds along the first axis are bounded by the second
charge at the same distance, with a constant independent of the distance. -/
theorem flow_le {i j : Fin N} (hij : i ≠ j) (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, |flow i j ν R| ≤ C * charge i j 2 ν (axis R) := by
  obtain ⟨-,hs,hp⟩ := Threshold.signed_input h.pos h.zero h.stationary h.gibbs
  have hb := h.pos
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr N.pos
  have hk : 0 < cost N β 3 := by unfold cost; positivity
  refine ⟨cost N β 3 ^ 2 / 2,by positivity,fun R => ?_⟩
  have h0 : axis 0 = 0 := by simp [axis]
  let M := mean ν [(0,i),(0,j),(axis R,i),(axis R,j)]
  have hm (a b c d : Fin N) (hw : ∀ σ : SpinConfiguration N,
      read [(axis R,d),(axis 0,b),(0,a),(axis R,c)] σ =
        read [(0,i),(0,j),(axis R,i),(axis R,j)] σ) :
      mean ν [(axis 1,b),(0,a),(axis R,c),(axis (R+1),d)] ≤ cost N β 3 ^ 2 * M := by
    have h1 := move_le hN h 0 b [(0,a),(axis R,c),(axis (R+1),d)]
    have h2 := move_le hN h R d [(axis 0,b),(0,a),(axis R,c)]
    have h3 : mean ν [(axis (R+1),d),(axis 0,b),(0,a),(axis R,c)] =
        mean ν [(axis 0,b),(0,a),(axis R,c),(axis (R+1),d)] := by
      unfold mean
      congr 1 with σ
      simp only [read_cons,read_nil]
      ring
    have h4 : mean ν [(axis R,d),(axis 0,b),(0,a),(axis R,c)] = M := by
      unfold M mean
      congr 1 with σ
      exact hw σ
    rw [h3,h4] at h2
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 hk.le)).trans_eq ?_
    simp only [List.length_cons,List.length_nil]
    ring
  let A (a b c d : Fin N) := mean ν [(axis 1,b),(0,a),(axis R,c),(axis (R+1),d)]
  have hf : flow i j ν R = -(A i j i j - A i j j i - (A j i i j - A j i j i)) := by
    have hi (a b c d : Fin N) := integrable_read ν [(axis 1,b),(0,a),(axis R,c),(axis (R+1),d)]
    have hd (a b : Fin N) : Integrable (fun σ => read [(axis 1,b),(0,a),(axis R,i),(axis (R+1),j)] σ -
        read [(axis 1,b),(0,a),(axis R,j),(axis (R+1),i)] σ) ν.toMeasure := (hi _ _ _ _).sub (hi _ _ _ _)
    rw [flow]
    unfold A mean
    rw [← integral_sub (hi _ _ _ _) (hi _ _ _ _),← integral_sub (hi _ _ _ _) (hi _ _ _ _),
      ← integral_sub (hd _ _) (hd _ _)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [current,cross,read_cons,read_nil]
    ring
  have hr (a b c d : Fin N) : 0 ≤ A a b c d := mean_nonneg hp _
  have u1 : A i j i j ≤ _ := hm i j i j fun σ => by simp only [h0,read_cons,read_nil]; ring
  have u2 : A i j j i ≤ _ := hm i j j i fun σ => by simp only [h0,read_cons,read_nil]; ring
  have u3 : A j i i j ≤ _ := hm j i i j fun σ => by simp only [h0,read_cons,read_nil]; ring
  have u4 : A j i j i ≤ _ := hm j i j i fun σ => by simp only [h0,read_cons,read_nil]; ring
  rw [hf,charge_two hs hij,abs_le]
  change _ ≤ _ ∧ _ ≤ cost N β 3 ^ 2 / 2 * (8 * M)
  have := hr i j i j
  have := hr i j j i
  have := hr j i i j
  have := hr j i j i
  change -(cost N β 3 ^ 2 / 2 * (8 * M)) ≤ _ ∧ _
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
