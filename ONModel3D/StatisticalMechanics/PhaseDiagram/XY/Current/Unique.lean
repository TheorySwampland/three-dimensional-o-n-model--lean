module

public import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Order.Filter.AtTopBot.Finset

/-! A second moment estimate for the sites visited by a unique infinite
orbit. The indicators need not be independent. The estimate uses their
common probability and an upper bound on their pair intersections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Site → Set Ω} {p : ℝ} {G : Site → ℝ}

theorem sq_sum_measure_le (hA : ∀ x, MeasurableSet (A x)) (S : Finset Site) :
    (∑ x ∈ S, μ.real (A x)) ^ 2 ≤ ∑ x ∈ S, ∑ y ∈ S, μ.real (A x ∩ A y) := by
  let I := fun x => (A x).indicator (1 : Ω → ℝ)
  let J := fun x y => (A x ∩ A y).indicator (1 : Ω → ℝ)
  let F := fun ω => ∑ x ∈ S, I x ω
  have hi (x) : Integrable (I x) μ := (integrable_const _).indicator (hA x)
  have hj (x y) : Integrable (J x y) μ := (integrable_const _).indicator ((hA x).inter (hA y))
  have hf : Integrable F μ := integrable_finsetSum _ fun i _ => hi i
  have he (ω) : F ω ^ 2 = ∑ x ∈ S, ∑ y ∈ S, J x y ω := by
    rw [sq]
    unfold F
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : ω ∈ A x <;> by_cases hy : ω ∈ A y <;> simp [I,J,hx,hy]
  have hsq : Integrable ((fun z : ℝ => z ^ 2) ∘ F) μ := by
    simp only [Function.comp_def,he]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hj x y
  have hc : ConvexOn ℝ Set.univ (fun z : ℝ => z ^ 2) := even_two.convexOn_pow
  have h := hc.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hf hsq
  have h1 : (∫ ω, F ω ∂μ) = ∑ x ∈ S, μ.real (A x) := by
    unfold F
    rw [integral_finsetSum _ fun x _ => hi x]
    exact Finset.sum_congr rfl fun x _ => integral_indicator_one (hA x)
  rw [h1] at h
  refine h.trans_eq ?_
  simp only [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hj x y)]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ fun y _ => hj x y]
  exact Finset.sum_congr rfl fun y _ => integral_indicator_one ((hA x).inter (hA y))

def pairAverage (G : Site → ℝ) (S : Finset Site) : ℝ :=
  (∑ x ∈ S, ∑ y ∈ S, G (y-x)) / (S.card : ℝ)^2

theorem sq_le_pairAverage (hA : ∀ x, MeasurableSet (A x)) (hp : ∀ x, μ.real (A x) = p)
    (h0 : G 0 = 1) (h : ∀ x y, x ≠ y → μ.real (A x ∩ A y) ≤ 2 * G (y-x))
    {S : Finset Site} (hs : S.Nonempty) : p^2 ≤ 2 * pairAverage G S := by
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  rw [pairAverage,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hc),mul_comm (p^2),← mul_pow]
  have he : (∑ x ∈ S, μ.real (A x)) = (S.card : ℝ) * p := by
    simp only [hp,Finset.sum_const,nsmul_eq_mul]
  rw [← he,Finset.mul_sum]
  refine (sq_sum_measure_le hA S).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  by_cases hxy : x = y
  · rw [hxy,sub_self,h0,mul_one]
    exact measureReal_le_one.trans one_le_two
  · exact h x y hxy

private theorem lag_sum_le (hG : ∀ z, |G z| ≤ 1) (S E : Finset Site)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ z, z ∉ E → |G z| < ε) (x : Site) :
    ∑ y ∈ S, |G (y-x)| ≤ S.card * ε + E.card := by
  have hcard : (S.filter fun y => y-x ∈ E).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun y => y-x) (fun _ h => (Finset.mem_filter.mp h).2)
    intro a _ b _ hab
    simpa only [sub_add_cancel] using congrArg (· + x) hab
  calc
    _ ≤ ∑ y ∈ S, (ε + if y-x ∈ E then 1 else 0) := by
      apply Finset.sum_le_sum
      intro y _
      split
      · exact (hG _).trans (le_add_of_nonneg_left hε.le)
      · rename_i hy
        rw [add_zero]
        exact (he _ hy).le
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_boole]
      exact add_le_add le_rfl (Nat.cast_le.mpr hcard)

/-- Only finitely many differences can have a large two-point function.
Each one occurs at most once for each fixed first endpoint. -/
theorem tendsto_pairAverage (hG : ∀ z, |G z| ≤ 1) (hg : Tendsto G cofinite (𝓝 0)) :
    Tendsto (pairAverage G) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' := half_pos hε
  have he := eventually_cofinite.mp (Metric.tendsto_nhds.mp hg (ε/2) hε')
  let E := he.toFinset
  have he' (z : Site) (hz : z ∉ E) : |G z| < ε/2 := by
    by_contra hn
    apply hz
    apply he.mem_toFinset.mpr
    change ¬ dist (G z) 0 < ε/2
    rwa [Real.dist_eq,sub_zero]
  have ht : Tendsto (fun S : Finset Site => (S.card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_card_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop ((E.card : ℝ) / (ε/2)))] with S hs hc
  have hsmall := (div_lt_iff₀ hε').mp hc
  have hrow : S.card * (ε/2) + E.card < ε * S.card := by linarith
  rw [Real.dist_eq,sub_zero,pairAverage,abs_div,abs_of_pos (sq_pos_of_pos hs),
    div_lt_iff₀ (sq_pos_of_pos hs)]
  calc
    _ ≤ ∑ x ∈ S, |∑ y ∈ S, G (y-x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S, (S.card * (ε/2) + (E.card : ℝ)) :=
      Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (lag_sum_le hG S E hε' he' x)
    _ < (S.card : ℝ) * (ε * S.card) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_lt_mul_of_pos_left hrow hs
    _ = _ := by ring

theorem tendsto_box_pairAverage (hG : ∀ z, |G z| ≤ 1) (hg : Tendsto G cofinite (𝓝 0)) :
    Tendsto (fun r => pairAverage G (box r)) atTop (𝓝 0) :=
  (tendsto_pairAverage hG hg).comp (tendsto_atTop.2 eventually_subset_box)

theorem measure_eq_zero_of_pairAverage (hA : ∀ x, MeasurableSet (A x))
    (hp : ∀ x, μ.real (A x) = p) (h0 : G 0 = 1)
    (h : ∀ x y, x ≠ y → μ.real (A x ∩ A y) ≤ 2 * G (y-x))
    (hg : Tendsto (fun r => pairAverage G (box r)) atTop (𝓝 0)) (x : Site) : μ (A x) = 0 := by
  have hu := hg.const_mul 2
  rw [mul_zero] at hu
  have hz : p^2 ≤ 0 := by
    refine ge_of_tendsto hu ?_
    filter_upwards [eventually_subset_box {0}] with r hr
    exact sq_le_pairAverage hA hp h0 h ⟨0,hr (Finset.mem_singleton_self _)⟩
  apply (measureReal_eq_zero_iff).mp
  rw [hp]
  exact sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
