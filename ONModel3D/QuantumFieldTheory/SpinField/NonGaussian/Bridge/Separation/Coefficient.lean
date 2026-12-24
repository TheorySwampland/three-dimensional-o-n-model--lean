module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Kernel

/-! First restore the unmodified single-site identity, then restore
a prescribed neutral shift of the source. These are separate uses of
the same summable bound in xy-threshold/separation.md (14). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (free_boundary twoPoint_pos)
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β]

local notation "μ" => XY.freeState β
local notation "G" => twoPoint μ

variable (L : Finset LatticeBond)

variable (β) in
def insertion (m : Counts L) (y : Site) : ℝ :=
  weakened β μ L (sector L m * (evaluation 0 / evaluation y)) / G y

variable (β) in
def source (m : Counts L) (y : Site) : ℝ :=
  Dipole.corr μ (sector L m * (evaluation 0 / evaluation y)) / G y

omit [IsBoundaryPhase β] in
theorem sum_source (m : Counts L) (y : Site) :
    HasSum (fun u => factor β u * insertion β L (m+u) y) (source β L m y) := by
  have h := (return_bonds (β := β) μ L (sector L m * (evaluation 0 / evaluation y))).div_const (G y)
  exact h.congr_fun fun u => by
    rw [insertion,sector_add,← mul_div_assoc,mul_right_comm (sector L m) (evaluation 0 / evaluation y)]

theorem sum_one (y : Site) :
    HasSum (fun u => factor β u * insertion β L u y) 1 := by
  have he : source β L 0 y = 1 := by
    rw [source,sector,XY.Current.monomial_zero,one_mul]
    have hd : Dipole.corr μ (evaluation 0 / evaluation y) = G y := by
      simpa only [sub_zero] using! Arm.freeState_dipole Threshold.beta_pos.le 0 y
    rw [hd,div_self (twoPoint_pos free_boundary y).ne']
  simpa only [zero_add,he] using sum_source (β := β) L 0 y

theorem weighted_bound (m : Counts L) :
    ∃ B : Counts L → ℝ, Summable B ∧ ∀ u y,
      0 ≤ factor β u * insertion β L (m+u) y ∧ factor β u * insertion β L (m+u) y ≤ B u := by
  obtain ⟨C,_,hc⟩ := weakened_bound (free_boundary (β := β)) L
  refine ⟨_,(summable_major (β := β) L).mul_left (C * major m),fun u y =>
    ⟨mul_nonneg (factor_pos _).le (div_nonneg (weakened_nonneg L _)
      (twoPoint_pos free_boundary y).le),?_⟩⟩
  refine (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hc (m+u) y)) (factor_pos u).le).trans_eq ?_
  rw [major_add]
  ring

theorem insertion_limit (m : Counts L) :
    ∃ a : ℝ, Tendsto (insertion β L m) cofinite (𝓝 a) := by
  obtain ⟨B,hB,hb⟩ := weighted_bound (β := β) L 0
  simp only [zero_add] at hb
  have hs := restore (f := fun u y => factor β u * insertion β L u y) free_boundary hB hb
    (sum_one L) (fun u => ⟨kernel β L (sector L u),factor β u * weakened β μ L (sector L u),
      localized_kernel L u,mul_nonneg (factor_pos u).le (sector_pos L u).le,fun y => by
        rw [relative,kernel,insertion]
        have hp := sector_pos (β := β) L u
        field_simp⟩)
  obtain ⟨a,ha⟩ := hs m
  exact ⟨a / factor β m,(ha.div_const _).congr fun _ => mul_div_cancel_left₀ _ (factor_pos _).ne'⟩

theorem source_limit (m : Counts L) :
    ∃ a : ℝ, Tendsto (source β L m) cofinite (𝓝 a) := by
  choose a ha using insertion_limit (β := β) L
  obtain ⟨B,hB,hb⟩ := weighted_bound (β := β) L m
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun y u => factor β u * insertion β L (m+u) y)
    (g := fun u => factor β u * a (m+u)) hB
    (fun u => (ha (m+u)).const_mul (factor β u))
    (Eventually.of_forall fun y u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb u y).1]
      exact (hb u y).2)
  exact ⟨_,ht.congr fun y => (sum_source L m y).tsum_eq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
