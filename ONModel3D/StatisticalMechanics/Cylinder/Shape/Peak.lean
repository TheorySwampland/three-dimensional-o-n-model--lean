module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Spectrum
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Full
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Standard

/-! The finite sum of spectral pairings in the common field units, and the pointwise spectral inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
open Excess (lower upper)
open Real

def scaledSpectrum (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ)
    (i : Fin N) (k : Frequency) :=
  ρ / m^2 * (spectrum N L β ρ m r t i k / (L.val:ℝ)^2)

def target (r : ℕ) (t : ℝ) (i : Fin N) (k : Frequency) :=
  if i = 0 then 0 else propagator r t k

def pairing (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  (∑ i : Fin N, ∑ p : Box L r, scaledSpectrum N L β ρ m r t i (represent L r p) ^ 2) / 2

def Peaks (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
    ∀ (i : Fin N) (k : Frequency), fundamental L r k →
      |scaledSpectrum N L β ρ m r t i k - target r t i k| ≤ C / Real.sqrt L.val ∧
      |scaledSpectrum N L β ρ m r t i k| ≤ C * upper δ L / height k ^ 2

def restricted (L : ℕ+) (r : ℕ) (f : Frequency → ℝ) :=
  {k | fundamental L r k}.indicator f

theorem restricted_apply {f : Frequency → ℝ} (hk : fundamental L r k) :
    restricted L r f k = f k :=
  Set.indicator_of_mem hk f

theorem restricted_zero {f : Frequency → ℝ} (hk : ¬ fundamental L r k) :
    restricted L r f k = 0 :=
  Set.indicator_of_notMem hk f

theorem target_le (r : ℕ) (ht : 0 < t) (i : Fin N) (k : Frequency) :
    |target r t i k| ≤ propagator r t k := by
  unfold target
  split
  · rw [abs_zero]
    exact (propagator_pos _ ht _).le
  exact le_of_eq (abs_of_pos (propagator_pos _ ht _))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
