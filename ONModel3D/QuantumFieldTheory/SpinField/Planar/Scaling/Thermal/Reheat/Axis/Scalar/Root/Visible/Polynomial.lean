module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Polynomial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith

/-! Finite point words approximate magnetic readings of the narrow
annulus in the reflected square. The argument works for any law
on the thermal orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Critical.Rotation (chart_injective mirrorPair)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open Plate.Lattice (negative square polynomial)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}

open Critical.Interaction
open Infrared.Moving (sample word unitLaw)
open Stress.Multiple.Expansion.Window (Block placeTest_compact placeTest_support)
open Stress.Shear.Net.Window (Atom)
open Forecast (Expansion evaluate)

def ball : Spacing := ⟨16,by norm_num⟩

theorem placed (A : Atom) :
    (A.val.place 3 ball 0).compact ∧
      ∀ j y, y ∈ tsupport ⇑((A.val.place 3 ball 0).f j) → ‖y‖ < 16 := by
  refine ⟨fun j => placeTest_compact _ _ _ (A.property.1.compact j),?_⟩
  intro j y hy
  obtain ⟨x,hx,rfl⟩ := placeTest_support 3 ball 0 (A.property.1.compact j) hy
  have h := Collision.norm_le_radius x
  rw [Stress.Geometry.interaction_radius] at h
  change ‖ball.val • x + 0‖ < 16
  rw [add_zero,norm_smul,Real.norm_of_nonneg ball.property.le]
  exact mul_lt_of_lt_one_right ball.property (h.trans_lt (A.property.2 j x hx))

theorem evaluate_depends (hS : IsRawField S) (s v : Spacing) (p : Expansion) :
    DependsOn (evaluate hS (lens s) v p) (boxAt s : Set Site) := by
  intro σ τ he
  simp only [evaluate,Finsupp.linearCombination_apply,Finsupp.sum,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply]
  exact Finset.sum_congr rfl fun X _ => congrArg (p X • ·) (annular_depends hS s v X he)

theorem Predictable.linear {ι : Type} (ha : Vanishing a) {Y : ℕ → ι → Infrared.Observable}
    (hy : ∀ i, Predictable b a z (fun k => behind (a k) (Y k i))) (q : ι →₀ ℝ) :
    Predictable b a z (fun k => behind (a k) (Finsupp.linearCombination ℝ (Y k) q)) := by
  induction q using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero]
    exact Predictable.zero
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq ha
  | single i c =>
    simp only [Finsupp.linearCombination_single]
    exact (hy i).smul c

variable {u : Spacing} {Y : FieldLaw 2} {η c C : ℝ}
    (h : Realization S b a z Q) (hS : IsRawField S)
    (hy : Realization S b (lens ∘ a) (gain u ∘ z) Y)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)

include h hy hg hη hc hC in
theorem expansion (hr : FirstZero.RegularLaw (unitLaw Y))
    (hk : RepresentsCompactMoments (unitLaw Y) (componentKernel Y)) (p : Expansion) :
    Predictable b a z
      (fun k => behind (a k) (evaluate hS (lens (a k)) (gain u (z k)) p)) := by
  refine Predictable.of_ordinary h.fine (Eventually.of_forall fun _ =>
    ⟨(evaluate hS _ _ p).continuous,evaluate_depends hS _ _ p⟩) ?_
  intro ε hε
  obtain ⟨q,hq⟩ := Forecast.polynomial_approx hy hS hr hk p hε
  let W (k : ℕ) (A : Atom) :=
    sample hS (lens (a k)) (gain u (z k)) (word (A.val.place 3 ball 0))
  have hw (A : Atom) : Predictable b a z (fun k => behind (a k) (W k A)) :=
    packet h hS u _ (placed A).2 hy hg hη hc hC (placed A).1
  refine ⟨_,Predictable.linear h.fine hw q,?_⟩
  exact hq.mono fun k hq' => ⟨(Finsupp.linearCombination ℝ (W k) q).continuous,hq'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
end
