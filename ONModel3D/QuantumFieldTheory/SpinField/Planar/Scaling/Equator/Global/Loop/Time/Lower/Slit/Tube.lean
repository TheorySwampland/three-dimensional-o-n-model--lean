module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Estimate

/-! A common prior measurement at the two ends of a curved slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Slit

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (spot Flat)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

def keep (f : Curve) (r e : ℝ) : Set ℂ :=
  Arm.Slot.D r ∩ {z | e*r ≤ |z.re - f.line r z.im|}

def seam (f : Curve) (r e : ℝ) : Set ℂ := Arm.Slot.D r \ keep f r e

def prior (f : Curve) (r a e : ℝ) : Set ℂ := keep f r e ∩ Arm.Opening.ends r a

def Tube (f : Curve) (U : Ultrafilter ℕ) (R : ℕ → ℝ) : Prop :=
  ∀ a s δ : ℝ, 0 < a → a ≤ 1/8 → 0 < s → 0 < δ → ∃ w : ℝ, 0 < w ∧
    ∀ᶠ i in U, ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ᶠ n in atTop,
      ∀ e : ℝ, 0 < e → e ≤ w → ∀ C D : Finset Sweep.Site,
        C ⊆ Plane.layer n \ sites ω (prior f (R i) a e) →
        D ⊆ Plane.layer n \ sites ω (prior f (R i) a e) →
        (∀ j ∈ C, position ω j ∈ Column f w (R i)) →
        (∀ j ∈ D, ‖position ω j‖ ≤ 5 * R i) →
        (∀ j ∈ C, ∀ k ∈ D, s*R i ≤ ‖position ω j - position ω k‖) →
          Prior.cmi (Plane.sample n) (Prior.flat (sites ω (prior f (R i) a e)))
            (Prior.flat C) (Prior.flat D) ≤ δ

end Slit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
