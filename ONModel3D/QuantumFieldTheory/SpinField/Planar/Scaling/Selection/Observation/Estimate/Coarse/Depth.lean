module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Rate

/-! # Depth and length comparisons above the final report fraction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open scoped Topology

variable {α κ A : ℝ} {g : ℕ → ℝ} {n m : ℕ}

theorem depth_tends (hA : 0 < A) :
    Tendsto (fun t : ℝ => depth A t) (𝓝[>] (0:ℝ)) atTop :=
  (tendsto_rpow_atTop hA).comp
    (tendsto_atTop_add_const_left _ 1 Response.Coarse.log_tends)

theorem depths (hA : 0 < A) (M₀ : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ g : ℕ → ℝ, ∀ n m, Adjacent g n m → g m ≤ τ →
      65536 ≤ depth A (g n) ∧ M₀ ≤ depth A (g m) ∧
      depth A (g m) ≤ 5/4 * depth A (g n) := by
  let u := Real.log 2 / ((5/4:ℝ)^A⁻¹-1)
  obtain ⟨σ,hσ,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (((depth_tends hA).eventually_ge_atTop (max 65536 M₀)).and
      (Response.Coarse.log_tends.eventually_ge_atTop u))
  refine ⟨σ/2,half_pos hσ,?_⟩
  intro g n m ha hm
  have hn : g n ≤ σ := ha.close.trans (by linarith only [hm])
  obtain ⟨hd,hl⟩ := hs ⟨ha.fine.trans_le ha.decrease, hn⟩
  exact ⟨(max_le_iff.mp hd).1, (max_le_iff.mp hd).2.trans (ha.depth_le hA.le),
    depth_ratio_of_lt ha hA (by norm_num : (1:ℝ) < 5/4) hl⟩

theorem depth_upper (hA : 0 ≤ A) (ha : Adjacent g n m)
    (hm : reportScale α κ m ≤ g m) :
    depth A (g m) ≤ depth A (reportScale α κ m) := by
  have h₀ := reportScale_pos α κ m
  refine Real.rpow_le_rpow ?_ ?_ hA
  · exact zero_le_one.trans (le_add_of_nonneg_right
      (Real.log_nonneg ((one_le_div ha.fine).mpr (ha.decrease.trans ha.coarse))))
  exact add_le_add_right (Real.log_le_log (by have := ha.fine; positivity)
    (one_div_le_one_div_of_le h₀ hm)) _

theorem lengths (ha : Adjacent g n m) (hm : reportScale α κ m ≤ g m) :
    length (reportScale α κ) m ≤ length g m ∧
    length (reportScale α κ) m / 2 ≤ length g n := by
  have hh : length (reportScale α κ) m ≤ length g m :=
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  exact ⟨hh, by linarith only [hh,ha.length_right]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse
end
