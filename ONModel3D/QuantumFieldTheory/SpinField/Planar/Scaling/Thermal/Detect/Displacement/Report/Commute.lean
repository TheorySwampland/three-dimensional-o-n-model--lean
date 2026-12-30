module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Moment
import Mathlib.Tactic.Ring

/-! The update of a cube commutes with the projection to observables that are
odd under the tangential mirror and invariant under internal signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Odd
open Stress.Fixed.Construction.Displacement.Report.Projection
open OrderedPhase.Wall
open StatisticalMechanics.PhaseDiagram (rotateConfig rotate_expectation rotate_fill)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {β : ℝ} {X Y : Observable} {r : ℕ}

theorem wall_point (hX : IsBoundedObservable X) (hX' : IsBoundedObservable (Fold.flip X)) (t : ℕ) :
    wall β t (Fold.flip X) = Fold.flip (wall β t X) := by
  funext σ
  let P : Parity := .axial 0
  let Λ := box (t-1)
  have hb : MapsBonds P.point := by
    rw [P.reindex]
    apply signedPermutation_mapsBonds
    intro i
    cases h : P.flip i <;> simp [direction,h]
  have hi : Function.Bijective P.point := P.involutive.bijective
  have hs : Stable P.point Λ := fun x => ⟨fun hx =>
    by simpa only [P.involutive x] using P.mem hx, P.mem⟩
  change wall β t (Fold.flip X) σ = wall β t X (σ ∘ P.point)
  rw [wall,wall,gibbsAverage_finite hX'.1,gibbsAverage_finite hX.1,← update_comp hb hi hs]
  rfl

theorem wall_rotate (hX : IsBoundedObservable X) (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    (hX' : IsBoundedObservable (X ∘ rotateConfig O)) (t : ℕ) :
    wall β t (X ∘ rotateConfig O) = wall β t X ∘ rotateConfig O := by
  funext σ
  rw [Function.comp_apply,wall,wall,gibbsAverage_finite hX'.1,gibbsAverage_finite hX.1]
  change _ = finiteExpectation β (box (t-1)) (O ∘ (fun x => (σ x).val))
    (fun η => X (fillRegion _ (rotateConfig O σ) η))
  rw [rotate_expectation]
  apply congrArg (finiteExpectation _ _ _)
  funext η
  rw [rotate_fill]
  rfl

theorem wall_add (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (t : ℕ) :
    wall β t (X + Y) = wall β t X + wall β t Y :=
  funext fun _ => integral_add (hX.integrable _) (hY.integrable _)

theorem wall_sub (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (t : ℕ) :
    wall β t (X - Y) = wall β t X - wall β t Y :=
  funext fun _ => integral_sub (hX.integrable _) (hY.integrable _)

theorem wall_smul (a : ℝ) (X : Observable) (t : ℕ) : wall β t (a • X) = a • wall β t X :=
  funext fun _ => integral_const_mul a _

theorem wall_average (hX : IsBoundedObservable X) (j : Fin 2) (t : ℕ) :
    wall β t (Fold.average j X) = Fold.average j (wall β t X) := by
  have hX' : IsBoundedObservable (X ∘ rotateConfig (Fold.reflect j)) :=
    rotate_bounded j hX
  rw [Fold.average,wall_smul,wall_add hX hX',wall_rotate hX _ hX']
  rfl

theorem wall_project (hX : IsBoundedObservable X) (t : ℕ) :
    wall β t (Fold.project X) = Fold.project (wall β t X) := by
  have h := average_bounded 1 (average_bounded 0 hX)
  have h' : IsBoundedObservable (Fold.flip (Fold.average 1 (Fold.average 0 X))) := by
    obtain ⟨hm,C,hC⟩ := h
    have hc : Continuous fun σ : SpinConfiguration 2 => σ ∘ Fold.M :=
      continuous_pi fun x => continuous_apply (Fold.M x)
    exact ⟨hm.comp hc.measurable,C,fun _ => hC _⟩
  rw [Fold.project,wall_smul,Fold.skew,wall_sub h h',wall_point h h',
    wall_average (average_bounded 0 hX),wall_average hX]
  rfl

theorem project_sub (X Y : Observable) :
    Fold.project (X - Y) = Fold.project X - Fold.project Y := by
  funext σ
  simp only [Fold.project,Fold.average,Fold.skew,Fold.flip,Pi.smul_apply,Pi.sub_apply,
    Pi.add_apply,Function.comp_apply,smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
