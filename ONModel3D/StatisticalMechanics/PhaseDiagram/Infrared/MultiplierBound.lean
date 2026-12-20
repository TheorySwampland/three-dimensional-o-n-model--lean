module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.MultiplierFourier
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Frequency
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-! The lazy walk has Fourier multipliers in the unit interval. At fixed
torus size the truncated energies increase to the nonzero-mode cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter StatMech.FrontierA
open scoped Topology

variable {k : ℕ}

theorem dispersion_le_twelve (χ : Periodic.Frequency k) :
    isingTorusCharacterDispersion χ ≤ 12 := by
  calc
    _ ≤ ∑ _ : Fin 3, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Complex.normSq_eq_norm_sq]
      have h := norm_sub_le (1 : ℂ) (χ (isingTorusStep i))
      rw [norm_one,AddChar.norm_apply] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)
    _ = _ := by norm_num

theorem torusWalk_multiplier_mem (χ : Periodic.Frequency k) :
    1 - isingTorusCharacterDispersion χ / 12 ∈ Set.Icc (0 : ℝ) 1 := by
  have hl : 0 ≤ isingTorusCharacterDispersion χ :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact ⟨sub_nonneg.mpr ((div_le_one (by norm_num : (0 : ℝ) < 12)).mpr
    (dispersion_le_twelve χ)),sub_le_self _ (by positivity)⟩

theorem monotone_potential_multiplier (χ : Periodic.Frequency k) :
    Monotone fun n : ℕ => (1 - (1 - isingTorusCharacterDispersion χ / 12) ^ n) ^ 2 := by
  intro m n hmn
  obtain ⟨hl,hu⟩ := torusWalk_multiplier_mem χ
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hl hu))
    (sub_le_sub_left (pow_le_pow_of_le_one hl hu hmn) 1) 2

theorem tendsto_potential_multiplier {χ : Periodic.Frequency k} (hχ : χ ≠ 0) :
    Tendsto (fun n : ℕ => (1 - (1 - isingTorusCharacterDispersion χ / 12) ^ n) ^ 2)
      atTop (𝓝 1) := by
  have hd := isingTorusCharacterDispersion_pos_of_ne_zero χ hχ
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (torusWalk_multiplier_mem χ).1
    (sub_lt_self _ (by positivity))
  simpa only [sub_zero,one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).pow 2

theorem monotone_dirichlet_torusPotential (g : DyadicTorus k → ℝ) :
    Monotone fun n : ℕ => isingTorusDirichlet (torusPotential n g) := by
  intro m n hmn
  simp only [dirichlet_torusPotential]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun χ hχ =>
    mul_le_mul_of_nonneg_left (monotone_potential_multiplier χ hmn)
      (div_nonneg (Complex.normSq_nonneg _)
        (isingTorusCharacterDispersion_pos_of_ne_zero χ (Finset.mem_erase.mp hχ).1).le)

theorem tendsto_dirichlet_torusPotential (g : DyadicTorus k → ℝ) :
    Tendsto (fun n : ℕ => isingTorusDirichlet (torusPotential n g)) atTop (𝓝 (frequencyCost g)) := by
  simp_rw [dirichlet_torusPotential,frequencyCost]
  apply Tendsto.div_const
  refine tendsto_finsetSum _ fun χ hχ => ?_
  have ht := tendsto_potential_multiplier (Finset.mem_erase.mp hχ).1
  simpa only [mul_one] using ht.const_mul
    (Complex.normSq (finiteTorusFourierCoeff g χ) / isingTorusCharacterDispersion χ)

theorem dirichlet_torusPotential_le (n : ℕ) (g : DyadicTorus k → ℝ) :
    isingTorusDirichlet (torusPotential n g) ≤ frequencyCost g :=
  (monotone_dirichlet_torusPotential g).ge_of_tendsto (tendsto_dirichlet_torusPotential g) n

theorem iSup_dirichlet_torusPotential (g : DyadicTorus k → ℝ) :
    (⨆ n : ℕ, isingTorusDirichlet (torusPotential n g)) = frequencyCost g := by
  have hb : BddAbove (Set.range fun n => isingTorusDirichlet (torusPotential n g)) :=
    ⟨frequencyCost g,by rintro _ ⟨n,rfl⟩; exact dirichlet_torusPotential_le n g⟩
  exact tendsto_nhds_unique (tendsto_atTop_ciSup (monotone_dirichlet_torusPotential g) hb)
    (tendsto_dirichlet_torusPotential g)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
