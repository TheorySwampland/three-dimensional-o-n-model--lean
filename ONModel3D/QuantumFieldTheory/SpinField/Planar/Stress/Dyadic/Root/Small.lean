module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Palm

/-! The two estimates under the original spin law. Only the cutoff
uses the intensity. The wall estimate keeps all displacements of a
marked update inside one signed sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (W : Grid.Window)

def WallSmall (ν : Grid.Law) (r : ℕ) (a D q M : ℝ) : Prop :=
  ∀ (p : Part) (b : Bool),
    (∫ ω, wallReading ν (total r (N.changes W ν p b ω)) r ∂(N.palmLaw b).toMeasure) ≤
      D * M ^ q * Real.exp (-(a * M))

def ClipSmall (ν : Grid.Law) (b : Bool) (L a D q M : ℝ) : Prop :=
  ∀ p : Part, (∫ σ, |N.clipping W ν p b L σ| ∂ν.toMeasure) ≤
    N.intensity b * (D * M ^ q * Real.exp (-(a * M)))

/-- A single constant for the free moments and the original-law estimates. -/
def comparisonPrice (k : ℕ) (W : Grid.Window) (D : ℝ) : ℝ :=
  max (jointPrice k W * 4 ^ 27)
    (max (clipPrice k W) (max D (projectionFactor * D)))

theorem comparisonPrice_pos (k : ℕ) (D : ℝ) : 0 < comparisonPrice k W D :=
  (mul_pos (jointPrice_pos W k) (by positivity)).trans_le (le_max_left _ _)

theorem price_le (k : ℕ) (D : ℝ) : D ≤ comparisonPrice k W D :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

variable {N W} {ν : Grid.Law} {r : ℕ} {b : Bool} {a a' D D' q q' L M : ℝ}

theorem remainder_mono (hM : 1 ≤ M) (hD : 0 ≤ D)
    (ha : a' ≤ a) (hd : D ≤ D') (hq : q ≤ q') :
    D * M ^ q * Real.exp (-(a * M)) ≤ D' * M ^ q' * Real.exp (-(a' * M)) := by
  have hp := zero_le_one.trans hM
  have ht := Real.rpow_le_rpow_of_exponent_le hM hq
  exact mul_le_mul (mul_le_mul hd ht (by positivity) (hD.trans hd))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha hp)))
    (by positivity) (mul_nonneg (hD.trans hd) (by positivity))

theorem WallSmall.mono (h : N.WallSmall W ν r a D q M) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (ha : a' ≤ a) (hd : D ≤ D') (hq : q ≤ q') : N.WallSmall W ν r a' D' q' M :=
  fun p b => (h p b).trans (remainder_mono hM hD ha hd hq)

theorem ClipSmall.mono (h : N.ClipSmall W ν b L a D q M) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (ha : a' ≤ a) (hd : D ≤ D') (hq : q ≤ q') : N.ClipSmall W ν b L a' D' q' M :=
  fun p => (h p).trans (mul_le_mul_of_nonneg_left
    (remainder_mono hM hD ha hd hq) (N.intensity_pos b).le)

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
