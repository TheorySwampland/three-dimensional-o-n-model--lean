module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Plane
import Mathlib.Tactic.Positivity

/-! Apply profile continuity to the damped family and the fixed plateau. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

open Motion
open Diagonal (price)
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

open Critical Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d T ε : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ}
variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)

include h hρ

theorem measured (hA : ∀ᶠ i in u, IsBoundedObservable (F i).A)
    (hd : 2 ≤ d) (hT : 0 < T) (hε : 0 < ε) :
    Measured (Optics.result A φ d) d T ε := by
  have hp := Surface.differentiable h A hρ hA hd
  have hd' := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hd).ne'
  constructor
  · obtain ⟨B,hB⟩ := (test_plateau ε).2
    refine measurable_reading hp hd' hT hε (y := id) (V := fun _ => Insertion.plateau ε)
      continuous_id (fun _ => test_plateau ε) ?_
    exact Surface.profile_continuous h A hρ hd hT continuous_id
      (((test_plateau ε).1.comp contDiff_snd).of_le (by simp)) (fun _ => hB)
  intro n
  let V (p : Point 2 × Point 2) := damp p.1 * sample n p.2
  refine measurable_reading hp hd' hT hε (y := Prod.fst) (V := V)
    continuous_fst (fun p => (damped _ (sample_test n p.2)).1) ?_
  obtain ⟨B,hB⟩ := sample_bound n
  have hv : ContDiff ℝ ∞ (Function.uncurry V) :=
    (damp_joint.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).mul
      ((sample_smooth n).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  refine Surface.profile_continuous h A hρ hd hT continuous_fst (hv.of_le (by simp))
    (B := (4^2*4^2)*B) ?_
  intro p q
  rw [show V p q = damp p.1 q * sample n p.2 q from rfl,abs_mul,abs_of_nonneg (damp_nonneg _ _)]
  refine mul_le_mul ?_ (hB _ _) (abs_nonneg _) (by norm_num)
  exact mul_le_mul (pow_le_pow_left₀ (chord_mem _ _).1 (chord_mem _ _).2 _)
    (pow_le_pow_left₀ (chord_mem _ _).1 (chord_mem _ _).2 _) (sq_nonneg _) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation
end
