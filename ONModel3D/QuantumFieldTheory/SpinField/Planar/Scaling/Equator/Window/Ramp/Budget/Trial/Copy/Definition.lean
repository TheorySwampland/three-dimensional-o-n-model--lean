module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Copy.Basic

/-! # Diagonal convention and trial columns for a weighted white report -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {μ : Channel.State} {X : ℝ} {D : Finset White.Tag} {A L : Finset Tag}
    {m : Tag → ℝ} {B : Tag → Tag → ℝ} {n : ℕ}

open Signs

def b (c : Copies X D 1) (d : ↥D) : Tag := c.tag (d,0)

def index (c : Copies X D 1) (d : White.Tag) : ℕ :=
  if hd : d ∈ D then (b c ⟨d,hd⟩).1 else 0

def label (c : Copies X D 1) (d : White.Tag) : Tag :=
  (index c d,{d.1},Real.sqrt (d.2 / X))

theorem label_eq (c : Copies X D 1) (d : ↥D) : label c d.val = b c d := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [label,index,dite_eq_left d.property]
  · exact (c.support (d,0)).symm
  simpa only [Nat.cast_one,Real.sqrt_one,div_one] using! (c.amplitude (d,0)).symm

theorem b_mem (c : Copies X D 1) (d : ↥D) : b c d ∈ c.labels :=
  mem_map.mpr ⟨(d,0),mem_univ _,rfl⟩

/-- White diagonal terms remain, since copies at the same site are
distinct answers. Old two-bit diagonals remain excluded. -/
def bulk (A : Finset Tag) (c : Copies X D 1) (u : ℝ)
    (m : Tag → ℝ) (B : Tag → Tag → ℝ) : ℝ :=
  interaction A u m B + u * (∑ d : ↥D, m (b c d) ^ 2) +
    u^2 * (2 * (∑ j ∈ A, ∑ d : ↥D, B j (b c d) ^ 2) +
      ∑ d : ↥D, ∑ e : ↥D, B (b c d) (b c e) ^ 2)

def column (A : Finset Tag) (c : Copies X D 1) (j : Tag) (B : Tag → Tag → ℝ) : ℝ :=
  (∑ k ∈ A, B j k ^ 2) + ∑ d : ↥D, B j (b c d) ^ 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy
end
