module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Plancherel

/-! Three-dimensional positive Fourier phases and raw spin coordinates scaled by L times the square root of the number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

variable {N : ℕ+}

abbrev Frequency := ℤ × Momentum

abbrev Box (L : ℕ+) (r : ℕ) := Periodic.T (r * L.val) L

def volume (L : ℕ+) (r : ℕ) := (r : ℝ) * (L.val : ℝ)^3

def residue (L : ℕ+) (r : ℕ) (k : Frequency) : Box L r :=
  (k.1, k.2 0, k.2 1)

def fundamental (L : ℕ+) (r : ℕ) (k : Frequency) : Prop :=
  (-(↑(r * L.val) : ℤ) ≤ 2 * k.1 ∧ 2 * k.1 < ↑(r * L.val)) ∧
    Admissible L (some k.2)

def wave (r : ℕ) (k : Frequency) :=
  (2 * Real.pi * k.1 / r)^2 + (2 * Real.pi)^2 * ∑ i, (k.2 i : ℝ)^2

def propagator (r : ℕ) (t : ℝ) (k : Frequency) := 1 / (wave r k + t)

def phase (L : ℕ+) (r : ℕ) [NeZero r] (k : Frequency) (x : Box L r) :=
  FixedCenter.Large.Spectrum.character (residue L r k) x

def fourier (L : ℕ+) (r : ℕ) [NeZero r] (k : Frequency) (f : Box L r → ℝ) :=
  FixedCenter.Large.Spectrum.transform f (residue L r k)

def reading (L : ℕ+) (r : ℕ) [NeZero r] (k : Frequency) (i : Fin N) (σ : Box L r → Spin N) :=
  fourier L r k (fun x => (σ x).val i) / ((L.val : ℝ) * Real.sqrt (volume L r) : ℝ)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
