module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Kernel

/-! First restore the unmodified single-site identity, then restore
a prescribed neutral shift of the source. These are separate uses of
the same summable bound in xy-threshold/separation.md (14). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (free_at_chi twoPoint_pos)
open scoped Topology

local notation "μ" => XY.freeState betaChi
local notation "G" => twoPoint μ

variable (L : Finset LatticeBond)

def insertion (m : Counts L) (y : Site) : ℝ :=
  weakened μ L (sector L m * (evaluation 0 / evaluation y)) / G y

def source (m : Counts L) (y : Site) : ℝ :=
  Dipole.corr μ (sector L m * (evaluation 0 / evaluation y)) / G y

theorem sum_source (m : Counts L) (y : Site) :
    HasSum (fun u => factor u * insertion L (m+u) y) (source L m y) := by
  have h := (return_bonds μ L (sector L m * (evaluation 0 / evaluation y))).div_const (G y)
  exact h.congr_fun fun u => by
    rw [insertion,sector_add,← mul_div_assoc,mul_right_comm (sector L m) (evaluation 0 / evaluation y)]

theorem sum_one (y : Site) :
    HasSum (fun u => factor u * insertion L u y) 1 := by
  have he : source L 0 y = 1 := by
    rw [source,sector,XY.Current.monomial_zero,one_mul]
    have hd : Dipole.corr μ (evaluation 0 / evaluation y) = G y := by
      simpa only [sub_zero] using! Arm.freeState_dipole Threshold.betaChi_pos.le 0 y
    rw [hd,div_self (twoPoint_pos free_at_chi y).ne']
  simpa only [zero_add,he] using sum_source L 0 y

theorem weighted_bound (m : Counts L) :
    ∃ B : Counts L → ℝ, Summable B ∧ ∀ u y,
      0 ≤ factor u * insertion L (m+u) y ∧ factor u * insertion L (m+u) y ≤ B u := by
  obtain ⟨C,_,hc⟩ := weakened_bound free_at_chi L
  refine ⟨_,(summable_major L).mul_left (C * major m),fun u y =>
    ⟨mul_nonneg (factor_pos _).le (div_nonneg (weakened_nonneg L _)
      (twoPoint_pos free_at_chi y).le),?_⟩⟩
  refine (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hc (m+u) y)) (factor_pos u).le).trans_eq ?_
  rw [major_add]
  ring

theorem insertion_limit (m : Counts L) :
    ∃ a : ℝ, Tendsto (insertion L m) cofinite (𝓝 a) := by
  obtain ⟨B,hB,hb⟩ := weighted_bound L 0
  simp only [zero_add] at hb
  have hs := restore (f := fun u y => factor u * insertion L u y) free_at_chi hB hb
    (sum_one L) (fun u => ⟨kernel L (sector L u),factor u * weakened μ L (sector L u),
      localized_kernel L u,mul_nonneg (factor_pos u).le (sector_pos L u).le,fun y => by
        rw [relative,kernel,insertion]
        have hp := sector_pos L u
        field_simp⟩)
  obtain ⟨a,ha⟩ := hs m
  exact ⟨a / factor m,(ha.div_const _).congr fun _ => mul_div_cancel_left₀ _ (factor_pos _).ne'⟩

theorem source_limit (m : Counts L) :
    ∃ a : ℝ, Tendsto (source L m) cofinite (𝓝 a) := by
  choose a ha using insertion_limit L
  obtain ⟨B,hB,hb⟩ := weighted_bound L m
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun y u => factor u * insertion L (m+u) y)
    (g := fun u => factor u * a (m+u)) hB
    (fun u => (ha (m+u)).const_mul (factor u))
    (Eventually.of_forall fun y u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb u y).1]
      exact (hb u y).2)
  exact ⟨_,ht.congr fun y => (sum_source L m y).tsum_eq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
