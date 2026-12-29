module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Removing a bit after averaging both sides of a local matrix -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Matrix UniqueCFT.Entropy
open scoped Matrix.Norms.L2Operator

variable {α : Type*} [DecidableEq α] {s u : Finset α} {i : α}

private theorem average_local (hi : i ∈ s) (M : Matrix (Pattern s) (Pattern s) ℂ) :
    ∃ N : Matrix (Pattern (s.erase i)) (Pattern (s.erase i)) ℂ, ‖N‖ ≤ ‖M‖ ∧
      average hi * Matrix.toEuclideanCLM (n := Pattern s) (𝕜 := ℂ) M * average hi =
        Wave.onRegion (Finset.erase_subset i s) N * average hi := by
  let Φ := bitCoordinates hi
  let T := Matrix.toEuclideanCLM (n := Pattern s) (𝕜 := ℂ) M
  obtain ⟨N, hN, he⟩ := mean_compress (Φ T)
  refine ⟨N, ?_, ?_⟩
  · exact hN.trans_eq ((StarAlgEquiv.norm_map Φ T).trans (Matrix.l2_opNorm_toEuclideanCLM M))
  · apply Φ.injective
    rw [map_mul, map_mul, map_mul]
    change bitCoordinates hi (average hi) * Φ T * bitCoordinates hi (average hi) =
      bitCoordinates hi (Wave.onRegion (Finset.erase_subset i s) N) * bitCoordinates hi (average hi)
    rw [bitCoordinates_average, bitCoordinates_onRegion]
    exact he

/-- Averaging a local operator on both sides lets one remove the selected bit
from its support while preserving its operator norm bound. -/
theorem average_onRegion (hs : s ⊆ u) (hi : i ∈ s) (M : Matrix (Pattern s) (Pattern s) ℂ) :
    ∃ N : Matrix (Pattern (s.erase i)) (Pattern (s.erase i)) ℂ, ‖N‖ ≤ ‖M‖ ∧
      average (hs hi) * Wave.onRegion hs M * average (hs hi) =
        Wave.onRegion ((Finset.erase_subset i s).trans hs) N * average (hs hi) := by
  obtain ⟨N, hN, he⟩ := average_local hi M
  refine ⟨N, hN, ?_⟩
  let T := Matrix.toEuclideanCLM (n := Pattern s) (𝕜 := ℂ)
  let F := (regionHom hs).comp T.symm.toStarAlgHom
  have hF (P : Matrix (Pattern s) (Pattern s) ℂ) : F (T P) = Wave.onRegion hs P := by
    change regionHom hs (T.symm (T P)) = Wave.onRegion hs P
    rw [StarAlgEquiv.symm_apply_apply, regionHom_apply]
  have hA : F (average hi) = average (hs hi) := by
    rw [average, map_smul, map_add, map_one, ← swap_eq_matrix hi]
    change (1/2 : ℂ) • (1 + F (T (flipMatrix hi))) = average (hs hi)
    rw [hF, ← swap_eq_onRegion]
    rfl
  have hR : F (Wave.onRegion (Finset.erase_subset i s) N) =
      Wave.onRegion ((Finset.erase_subset i s).trans hs) N := by
    change regionHom hs (T.symm (Wave.onRegion (Finset.erase_subset i s) N)) = _
    rw [regionHom_apply, onRegion_trans]
  have he' := congrArg F he
  change F (average hi * T M * average hi) =
    F (Wave.onRegion (Finset.erase_subset i s) N * average hi) at he'
  simpa only [map_mul, hA, hF, hR] using he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
