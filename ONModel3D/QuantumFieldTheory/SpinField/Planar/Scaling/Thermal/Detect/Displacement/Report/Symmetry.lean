module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Wall
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-!
# Symmetries of a conditional prediction
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open OrderedPhase.Wall
open StatisticalMechanics.PhaseDiagram (rotateConfig rotate_expectation rotate_fill)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {P : Parity}

theorem wall_odd (hX : Test r X P) (t : ℕ) (σ : SpinConfiguration 2) :
    wall β t X (σ ∘ P.point) = -wall β t X σ := by
  let Λ := box (t-1)
  have hb : MapsBonds P.point := by
    rw [P.reindex]
    apply signedPermutation_mapsBonds
    intro i
    cases h : P.flip i <;> simp [direction,h]
  have hi : Function.Bijective P.point := P.involutive.bijective
  have hs : Stable P.point Λ := fun x => ⟨fun hx =>
    by simpa only [P.involutive x] using P.mem hx, P.mem⟩
  rw [wall, gibbsAverage_finite hX.bounded.1, gibbsAverage_finite hX.bounded.1,
    ← update_comp hb hi hs]
  simp only [Λ, hX.odd, finiteExpectation, neg_mul, integral_neg, neg_div]

theorem wall_internal (hX : Test r X P) (t : ℕ)
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (hO : O ∈ P.internal)
    (σ τ : SpinConfiguration 2) (h : ∀ u, (τ u).val = O (σ u).val) :
    wall β t X τ = wall β t X σ := by
  have he : τ = rotateConfig O σ := funext fun i => Subtype.ext (h i)
  rw [he, wall, gibbsAverage_finite hX.bounded.1, gibbsAverage_finite hX.bounded.1]
  change finiteExpectation β (box (t-1)) (O ∘ (fun x => (σ x).val))
    (fun η => X (fillRegion _ (rotateConfig O σ) η)) = _
  rw [rotate_expectation]
  apply congrArg (finiteExpectation _ _ _)
  funext η
  rw [rotate_fill]
  exact hX.invariant O hO _ _ fun _ => rfl

theorem wall_test (hX : Test r X P) {t : ℕ} (ht : 0 < t) (hr : r ≤ t) :
    Test t (wall β t X) P :=
  ⟨(bounded_update hX.bounded) _, support hX.bounded.1 ht (dependsOn_box_mono hr hX.support),
    wall_internal hX t, wall_odd hX t⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
