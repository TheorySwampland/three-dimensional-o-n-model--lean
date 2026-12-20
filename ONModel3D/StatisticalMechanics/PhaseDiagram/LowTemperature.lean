module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Green
public import ONModel3D.StatisticalMechanics.PhaseDiagram.HighTemperature

/-! Low-temperature order and positivity of the exact thermodynamic
threshold. All constants in the Green estimate are independent of the
number of spin components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

theorem torusMean_lower_bound {C β : ℝ} {k : ℕ}
    (hC : Periodic.greenTrace k ≤ (Fintype.card (DyadicTorus k) : ℝ) * C)
    (hβ : 0 < β) (N : ℕ+) :
    1 - (N : ℝ) * C / β ≤
      ∫ η, ‖torusMean η‖ ^ 2 ∂(torusLaw N β (dyadicProjection k)).toMeasure := by
  let n : ℝ := Fintype.card (DyadicTorus k)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  let ρ := torusLaw N β (dyadicProjection k)
  let B := (Finset.univ : Finset (Periodic.Frequency k)).erase 0
  have hi (j : Fin N) :
      Integrable (fun η => ∑ χ ∈ B, Periodic.modeSquare j χ η) ρ.toMeasure :=
    integrable_finsetSum _ fun χ _ => Periodic.integrable_modeSquare j χ ρ
  have hs : (∫ η, ∑ j, ∑ χ ∈ B, Periodic.modeSquare j χ η ∂ρ.toMeasure) ≤
      (N : ℝ) * (n / β * Periodic.greenTrace k) := by
    rw [integral_finsetSum _ (fun j _ => hi j)]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      Periodic.sum_modeSquare_bound hβ (j : Fin N) k)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  have hm : Integrable (fun η => ‖torusMean η‖ ^ 2) ρ.toMeasure :=
    ((continuous_torusMean N (DyadicTorus k)).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [B,Periodic.nonzero_mode_identity,integral_const_mul] at hs
  rw [integral_sub (integrable_const _) hm,integral_const,probReal_univ,one_smul] at hs
  have hh : 1 - (∫ η, ‖torusMean η‖ ^ 2 ∂ρ.toMeasure) ≤ (N : ℝ) * C / β := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hn)).mp
    refine hs.trans ?_
    calc
      _ ≤ (N : ℝ) * (n / β * (n * C)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC (by positivity)) (by positivity)
      _ = _ := by ring
  exact sub_le_comm.mp hh

theorem exists_bulk_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ+) (β : ℝ), 0 < β →
      1 - (N : ℝ) * C / β ≤ spontaneousMagnetization N β ^ 2 := by
  obtain ⟨C,hC,hb⟩ := Periodic.exists_greenTrace_bound
  refine ⟨C,hC,fun N β hβ => ?_⟩
  exact sq_spontaneousMagnetization_ge_of_torus
    (t := fun _ => β) tendsto_const_nhds eventually_injOn_dyadic
    (Eventually.of_forall fun k => torusMean_lower_bound (hb k) hβ N)

theorem exists_low_temperature_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ+) (β : ℝ), (N : ℝ) * C < β →
      0 < spontaneousMagnetization N β := by
  obtain ⟨C,hC,h⟩ := exists_bulk_lower_bound
  refine ⟨C,hC,fun N β hβ => ?_⟩
  have hp : 0 < β := lt_trans (by positivity) hβ
  have hs := (sub_pos.mpr ((div_lt_one hp).mpr hβ)).trans_le (h N β hp)
  exact lt_of_le_of_ne (spontaneousMagnetization_mem_Icc N β).1 fun he => by
    rw [← he,sq,zero_mul] at hs
    exact lt_irrefl _ hs

theorem exists_ordered (N : ℕ+) : ∃ β : ℝ, 0 < β ∧ 0 < spontaneousMagnetization N β := by
  obtain ⟨C,hC,h⟩ := exists_low_temperature_interval
  exact ⟨(N : ℝ) * C + 1,by positivity,h N _ (lt_add_one _)⟩

/-- This is the first conjunct of the phase diagram for every positive N. -/
theorem criticalBeta_pos (N : ℕ+) : 0 < criticalBeta N :=
  (criticalBeta_pos_iff_ordered N).mpr (exists_ordered N)

theorem criticalBeta_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ+, (1/1000 : ℝ) ≤ criticalBeta N ∧ criticalBeta N ≤ (N : ℝ) * C := by
  obtain ⟨C,hC,h⟩ := exists_low_temperature_interval
  refine ⟨C,hC,fun N => ⟨criticalBeta_lower_bound (exists_ordered N),?_⟩⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  exact criticalBeta_le_of_pos (by positivity) (h N _ (lt_add_of_pos_right _ hε))

theorem tendsto_spontaneousMagnetization_atTop (N : ℕ+) :
    Tendsto (spontaneousMagnetization N) atTop (𝓝 1) := by
  obtain ⟨C,hC,h⟩ := exists_bulk_lower_bound
  have ht : Tendsto (fun b : ℝ => 1 - (N : ℝ) * C / b) atTop (𝓝 1) := by
    have hz : Tendsto (fun b : ℝ => (N : ℝ) * C / b) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (N : ℝ) * C)).div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun b => (spontaneousMagnetization_mem_Icc N b).2)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  obtain ⟨ha,hu⟩ := spontaneousMagnetization_mem_Icc N b
  exact (h N b hb).trans (by rw [sq]; exact mul_le_of_le_one_right ha hu)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
