module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Scale

/-! # Choosing the height spacing

Fix the number of shells first. Choosing the private scale as a
fixed fraction of the segment width keeps the number of height
variables per group independent of the block multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


namespace Band

variable {N : Nets} {ν : Grid.Law} {m : ℝ} {n : ℕ}

def spacing (n : ℕ) (m : ℝ) : ℝ := m * margin n / 1000

def costRadius (n : ℕ) : ℕ := ⌈252000 / margin n⌉₊

theorem spacing_pos (n : ℕ) (hm : 0 < m) : 0 < spacing n m :=
  div_pos (mul_pos hm (margin_pos n)) (by norm_num)

theorem spacing_le (n : ℕ) (hm : 0 < m) : spacing n m ≤ m := by
  have hu : margin n ≤ 1 := by
    unfold margin
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold spacing
  linarith only [hm,mul_le_mul_of_nonneg_left hu hm.le]

theorem radius_eq (n : ℕ) (hm : 0 < m) :
    scaleRadius m (spacing n m) = costRadius n := by
  have hδ := margin_pos n
  have he : 252 * m / (m * margin n / 1000) = 252000 / margin n := by
    field_simp
    ring
  rw [scaleRadius,spacing,he,costRadius]

theorem lengths_small (hc : N.Comparable) (b : Bool) (hm : 100 ≤ m) (d : Bool) :
    N.length d ≤ (3:ℝ)/10 * width ⌊m * N.length b⌋₊ := by
  have he := (block_bounds hm (N.length_four b)).1
  linarith only [N.length_pos b,hc d b,he,mul_le_mul_of_nonneg_right hm (N.length_pos b).le]

theorem space_of_spacing (hc : N.Comparable) (b : Bool) (hm : 100 ≤ m)
    (hn : 100 / margin n ≤ m) (hD : N.D = spacing n m) :
    Space N b ⌊m * N.length b⌋₊ n := by
  have hδ := margin_pos n
  have hl := N.length_pos b
  have hu := (block_bounds hm (N.length_four b)).1
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hn) hl.le
  have h₂ := mul_le_mul_of_nonneg_left hu hδ.le
  refine ⟨hD.symm ▸ spacing_pos n (by linarith),lengths_small hc b hm,?_,?_⟩
  · linarith only [N.length_four b,h₁,h₂]
  rw [hD,spacing]
  have hr := div_le_self hl.le (show 1 ≤ (N.k:ℝ) by linarith [N.hk])
  linarith only [hr,h₁,h₂,hl]

theorem block_large (hm : 100 ≤ m) {ℓ : ℝ} (hℓ : 4 ≤ ℓ) : 1 ≤ ⌊m * ℓ⌋₊ := by
  exact Nat.le_floor (show ((1:ℕ):ℝ) ≤ m * ℓ by
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
