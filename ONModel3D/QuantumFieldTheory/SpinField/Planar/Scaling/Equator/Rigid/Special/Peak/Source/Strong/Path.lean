module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Window

/-! Specify the real affine path for a local comparison at zero length. Both signs of the direction are tested for positivity. The small step is measured in the same parameter as the series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}


open Expansion (affine)

structure Path (f g : Point 2 → ℝ) (H D : ℝ) (n : ℕ) (y : Point 2) : Prop where
  base : PositiveSource f ceiling
  direction : PositiveSource g ceiling
  localize : ∃ R ≥ (1:ℝ), (∀ p, ‖p‖ > R → g p = 0) ∧ (∀ p, D*R^n*g p ≤ 1)
  test : ∀ t : ℝ, |t| ≤ 1 → Check (affine f g t) 0 H y
  positive : ∀ t : ℝ, |t| ≤ 1 → PositiveSource (affine f g t) ceiling

def Paths (d D H : ℝ) (n k : ℕ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∃ f : Point 2 → ℝ,
    ∀ L ≥ R^k, ∀ y : Point 2, ‖y‖ ≤ R → ∃ g : Point 2 → ℝ, ∃ t : ℝ,
      |t| ≤ R^k/L^2 ∧ Path f g H D n y ∧
      affine f g (t/2) ≤ density d L 0 ∧
      ∀ p, ‖p‖ ≤ 12*R^2 → density d L 0 p = affine f g (t/2) p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
