module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clock

/-! The actual charge estimate for a pair with distant contacts.
Allow the cutting scale to be slightly larger than the angular
displacement, using a countable sequence of exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric Filter Real MeasureTheory
open Latitude (belt widths)
open Loop.Ratio (radius)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def width (m : ℕ) (β : ℝ) := β ^ (1-1/(m:ℝ))

def ArcPrice (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ᶠ m : ℕ in atTop,
    ∃ D > (0:ℝ), ∃ σ > (0:ℝ), ∃ ε > (0:ℝ),
    ∀ β ∈ Ioc (0:ℝ) ε, ∀ θ ∈ belt, ∀ X Y g,
      Sweep C β X Y g → Wide θ g →
      (∀ r ∈ widths, |radialSize θ g r-r| ≤ 1/1000) →
      let A := Edge.cut C (width m β) g X
      let B := Edge.cut C (width m β) g Y
      (∀ r ∈ widths, Slice.Readable (radius (θ,r)) (t (θ,r)) (A r) (B r)) →
      ∃ f : ℝ → ℝ, IntegrableOn f widths ∧
        (∫ r in widths, f r) ≤ D * β^(1+σ) ∧
          ∀ᵐ r : ℝ ∂volume.restrict widths,
            (Slice.arm (Table.net G (θ,r)) x (A r) (B r)).toReal ≤ f r

def Schedule (F : Readout) (u : ℝ → ℝ) : Prop :=
  ∃ B : ℕ, 4 < B ∧ ∃ D > (0:ℝ), ∃ σ > (0:ℝ), ∃ ε > (0:ℝ),
    ∀ (n i : ℕ) (e : Bool) (k : ℕ),
      let h := step n e
      h ∈ Ioc (0:ℝ) ε → 2*π/(2:ℝ)^k ∈ Icc (h^B/2) (h^B) →
      Bounds (D*h^(1+σ)) (discrepancy F u (Reading.angle n i) h k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
