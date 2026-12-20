module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Rare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RareSum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BinaryAvoid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Covariance
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.ClusterBound

/-! The positive-boundary truncated correlation, combining (6) and (7)
of continuity/scalar-variance/finite.md, lines 59–95. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open Binary (clusters component clusters_avoid clusters_reveal_le tendsto_clusters_avoid_one)

variable {β : ℝ}

theorem plus_rare (hb : 0 < β) (hm : magnetization (plus β) 0 ≠ 0) :
    ∃ r : ℕ, 0 < r ∧ ∀ x : Site, ∀ L : ℕ, dist x 0 = (L:ℝ) → 2*r ≤ L → ∃ k : ℕ,
      0 < k ∧ L < 32*r*k^4 ∧ 0 ≤ OrderedPhase.truncated (plus β) x ∧
      OrderedPhase.truncated (plus β) x ≤
        2 * Real.exp (-(k:ℝ)) + (1-((Real.tanh β)^2)^(3*(2*r+1)^3))^((k+1)/2) := by
  obtain ⟨r, hr, hrare⟩ := rare hb hm
  refine ⟨r, hr, ?_⟩
  intro x L hL hdist
  obtain ⟨k, A, hk, _, hsize, hcard, hgood, hpath⟩ := exists_spread x hr hdist
  have ht := tendsto_clusters_avoid_one hb.le x
  refine ⟨k, hk, hsize, ge_of_tendsto ht (Eventually.of_forall fun _ => measureReal_nonneg), ?_⟩
  have havoid (U : Finset Site) (_ : U.Nonempty) : ∀ᶠ l in atTop,
      (clusters β l x 0).real {o | Disjoint (component o) (U : Set Site)} ≤
        2 * mismatch (Ising.plusLaw β l) U := by
    filter_upwards [eventually_subset_box U] with l hu
    exact clusters_avoid hb.le x 0 hu
  have hinside : ∀ᶠ l in atTop, ∀ C ∈ A, cells r C ⊆ box l :=
    (eventually_all_finset _).mpr fun C _ => eventually_subset_box (cells r C)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hbad := hrare r le_rfl (Ω := Bits) (fun l => clusters β l x 0) (fun _ => component)
    havoid hk hcard hgood δ hδ
  refine le_of_tendsto ht ?_
  filter_upwards [hbad, hinside, eventually_subset_box {x,0}] with l h₁ hi hxy
  have h₂ := clusters_reveal_le hb.le (hxy (by simp : x ∈ ({x,0} : Finset Site)))
    (hxy (by simp : (0:Site) ∈ ({x,0} : Finset Site))) hL hgood hpath hi
  rw [add_right_comm]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  intro o ho
  by_cases he : o ∈ bad r k A component
  · exact .inl he
  · exact .inr ⟨ho, he⟩

theorem plus_summable (hb : 0 < β) (hm : magnetization (plus β) 0 ≠ 0) :
    Summable (OrderedPhase.truncated (plus β)) := by
  obtain ⟨r, _, h⟩ := plus_rare hb hm
  have ht : 0 < Real.tanh β := by
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)
  have hC : 1-((Real.tanh β)^2)^(3*(2*r+1)^3) ∈ Set.Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (sq_nonneg _) (Real.tanh_sq_lt_one _).le),
      sub_lt_self _ (by positivity)⟩
  exact (summable_of_rare hC r h).of_abs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
