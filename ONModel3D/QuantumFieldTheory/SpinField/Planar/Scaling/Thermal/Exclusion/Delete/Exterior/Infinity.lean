module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Wall

/-! Quantitative wall duality along the positive ray. The same two
constants work at every fixed physical radius for every lattice
reading in the corresponding first-moment unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Radial (jet)
variable {M a : ℝ} {n : ℕ}

theorem wall_limit (ha : 0 < a) (ha' : a ≤ 1) (hm : 0 < M) (hn : d ≤ n)
    (h : ∀ s : ℝ, 0 < s → ∀ X : ι → Observable, Probe l N s X →
      ∃ F : ℝ → ℝ,
        (∀ y : ℝ, a⁻¹ * s < y → Tendsto (pairing X V y) (m.curry l) (𝓝 (F y))) ∧
        (∀ y : ℝ, a⁻¹ ≤ y → AnalyticAt ℝ (scaled s d F) y) ∧
        ∀ k : ℕ, k ≤ n + 2 → ∀ y : ℝ, a⁻¹ ≤ y →
          |jet d (scaled s d F) k y| ≤ M * y ^ (-d)) :
    ∃ B > (0 : ℝ), ∀ s : ℝ, 0 < s → ∀ X : ι → Observable,
      (∀ᶠ j in l, UnitWall ⌊s * N j⌋₊ (X j)) →
      ∃ (G : ℝ → ℝ) (b : ℝ), Tendsto G atTop (𝓝 b) ∧
        ∀ y : ℝ, a⁻¹ * s < y →
          Tendsto (fun z => y ^ (2 * d) * pairing X V y z) (m.curry l) (𝓝 (G y)) ∧
          |G y| ≤ B * s ^ d ∧ |G y - b| ≤ B * s ^ (d + 1) * y⁻¹ := by
  let B := max (Radial.cost a d M (n+1)) (Radial.cost a d M n)
  refine ⟨B,lt_max_of_lt_left (Radial.cost_pos ha hm _ _),?_⟩
  intro s hs X hx
  obtain ⟨F,hF,hf,hj⟩ := h s hs X (wall_probe hx)
  have hg := Radial.growth (n := n+1) ha hf hj
  obtain ⟨b,hb,he⟩ := asymptotic ha ha' hm hn hs hg
  refine ⟨_,b,hb,?_⟩
  intro y hy
  have hp : 0 < y := (mul_pos (inv_pos.mpr ha) hs).trans hy
  have hl := hg.bounded ha' hm.le (hn.trans (Nat.cast_le.mpr (Nat.le_succ n)))
    (div_pos hs hp) ((div_lt_iff₀ hp).mpr ((inv_mul_lt_iff₀ ha).mp hy))
  refine ⟨(hF y hy).const_mul _,?_,(he y hy).trans ?_⟩
  · rw [← rescale F d hs hp,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hs _),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hl.trans (le_max_left _ _)) (Real.rpow_pos_of_pos hs _).le
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
