module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Space
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! Both screen supports project into any prescribed enlargement of the
closed physical window. The small grid ratio is fixed before sampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Set Metric Finset StatisticalMechanics PhaseDiagram.Pressure
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Prior.Square (below embed_le)
open Plane (place)
open Recovery.Block
open Recovery.Block.Screen (region)

private theorem projected_distance {k : ℕ} {x : QFTModel.ONModel3D.Site} {j : Sweep.Site}
    (h : x ∈ move (place j) (box k)) :
    ‖embed (below x) - embed j‖ ≤ 2*k := by
  have hb (i : Fin 2) : |((below x) i : ℝ) - j i| ≤ k := by
    rw [abs_le]
    fin_cases i
    · have hu := Cover.mem_cube.mp h 1
      change j 0 - (k:ℤ) ≤ x 1 ∧ x 1 ≤ j 0 + (k:ℤ) at hu
      have h₁ : (j 0 : ℝ) - k ≤ x 1 := by exact_mod_cast hu.1
      have h₂ : (x 1 : ℝ) ≤ j 0 + k := by exact_mod_cast hu.2
      change -(k:ℝ) ≤ (x 1 : ℝ) - j 0 ∧ (x 1 : ℝ) - j 0 ≤ k
      exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
    · have hu := Cover.mem_cube.mp h 2
      change j 1 - (k:ℤ) ≤ x 2 ∧ x 2 ≤ j 1 + (k:ℤ) at hu
      have h₁ : (j 1 : ℝ) - k ≤ x 2 := by exact_mod_cast hu.1
      have h₂ : (x 2 : ℝ) ≤ j 1 + k := by exact_mod_cast hu.2
      change -(k:ℝ) ≤ (x 2 : ℝ) - j 1 ∧ (x 2 : ℝ) - j 1 ≤ k
      exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  rw [← map_sub]
  have hu := embed_le (below x-j)
  simp only [Pi.sub_apply,Int.cast_sub] at hu
  linarith only [hu,hb 0,hb 1]

theorem screen_support {K B : Set ℂ} (hK : IsCompact K) (ho : IsOpen B) (hKB : K ⊆ B) :
    ∃ J₀ : ℕ, 1024 ≤ J₀ ∧ ∀ (J : ℕ), J₀ ≤ J → ∀ (a : Circle) (N : ℝ), 0 < N →
      ∀ A : Finset Sweep.Site, (∀ j ∈ A, N⁻¹ • embed j ∈ rotation a ⁻¹' K) →
      ∀ x ∈ region (A.image place) (800*⌊N/(J:ℝ)⌋₊),
        N⁻¹ • embed (below x) ∈ rotation a ⁻¹' B := by
  obtain ⟨δ,hδ,hct⟩ := hK.exists_cthickening_subset_open ho hKB
  obtain ⟨J,hJ⟩ := exists_nat_ge (1600/δ)
  refine ⟨max 1024 J,le_max_left _ _,fun j hj a N hN A hA x hx => ?_⟩
  have hJj : (J:ℝ) ≤ j := by exact_mod_cast (le_max_right 1024 J).trans hj
  have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  apply hct
  apply mem_cthickening_of_dist_le _ (rotation a (N⁻¹ • embed i)) _ _ (hA i hi)
  rw [LinearIsometryEquiv.dist_map,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
  have hp := mul_le_mul_of_nonneg_left (projected_distance hxz) (inv_nonneg.mpr hN.le)
  have hf := Nat.floor_le (div_nonneg hN.le hj'.le)
  have h' : 1600/(j:ℝ) ≤ δ := by
    apply (div_le_iff₀ hj').mpr
    exact ((div_le_iff₀' hδ).mp hJ).trans (mul_le_mul_of_nonneg_left hJj hδ.le)
  push_cast at hp
  have hs := mul_le_mul_of_nonneg_left hf (show 0 ≤ 1600*N⁻¹ by positivity)
  have he : 1600*N⁻¹*(N/(j:ℝ)) = 1600/(j:ℝ) := by
    rw [← mul_div_assoc, mul_assoc, inv_mul_cancel₀ hN.ne',mul_one]
  rw [he] at hs
  linarith only [hp,hs,h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
