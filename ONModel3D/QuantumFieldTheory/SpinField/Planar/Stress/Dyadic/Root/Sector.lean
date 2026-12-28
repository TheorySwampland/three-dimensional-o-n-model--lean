module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Sector

/-! Uniform bounds on the mean variation of separated spin windows,
before taking a square root or changing the spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

def SectorAt (ν : Grid.Law) (W : Grid.Window) (k : ℕ) (d ℓ₀ M E : ℝ) : Prop :=
  ∀ P : Nets, P.k = k → P.D = d → P.Comparable →
    (∀ b, ℓ₀ ≤ P.length b) → (∀ b, M / 2 ≤ P.depth b ∧ P.depth b ≤ 4 * M) →
    ∀ r : ℕ, 6 * P.reach ≤ r → ∀ ω i, P.anchor ω i = 0 →
      P.SectorTV W ν r ω i E

def SectorBound (ν : Grid.Law) (W : Grid.Window) (k : ℕ) (d a D q : ℝ) : Prop :=
  ∃ ℓ₀ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    SectorAt ν W k d ℓ₀ M (D * M ^ q * Real.exp (-(a * M)))

theorem sector_scale {D a q M : ℝ} (hD : 1 ≤ D) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hM : 1 ≤ M) :
    let E := D * M ^ q * Real.exp (-(a * M))
    let d := 2 * D * M ^ q * Real.exp (-(a / 2 * M))
    0 ≤ E ∧ 2 * E ≤ d ∧ Real.sqrt E ≤ d := by
  let z := Real.exp (-(a / 2 * M))
  have hm := zero_le_one.trans hM
  have hz : 0 < z := Real.exp_pos _
  have hu : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have ht : Real.exp (-(a * M)) = z^2 := by
    unfold z
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hx := Real.one_le_rpow hM hq
  have hy : 1 ≤ D * M ^ q := one_le_mul_of_one_le_of_one_le hD hx
  dsimp only
  rw [ht]
  refine ⟨by positivity,?_,?_⟩
  · rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hz.le hu)
      (by positivity)
  · rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hz.le,mul_assoc (2:ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ hz.le
    have hs : Real.sqrt (D * M ^ q) ≤ D * M ^ q :=
      (Real.sqrt_le_left (zero_le_one.trans hy)).mpr
        (le_self_pow₀ hy (by decide : (2:ℕ) ≠ 0))
    exact hs.trans (le_mul_of_one_le_left (zero_le_one.trans hy) one_le_two)

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
