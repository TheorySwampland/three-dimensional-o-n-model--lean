module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Gap
import Mathlib.Tactic.Linarith

/-! A positive time next to the inserted reading allows the product of its
lattice operator with a second reading to pass to the physical limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

namespace Point

variable {ρ a b : ℝ} (X : Point U t ρ) {P : Patch} {Y : operators Wave.Layer}

include ht in
/-- Split the lattice heat next to the second reading, keeping the rounding
error on the side of the insertion. -/
theorem split_before (hB : Current.BoundedTwist) (hρ : 0 ≤ ρ) (ha : 16*ρ < a) (hb : 32*ρ < b) :
    ∃ S : ℕ → Whole ν →L[ℂ] Whole ν, Tame U S ∧
      ∀ᶠ i in U, X.row hν a b i = S i * step hν ^ count t (b/2) i := by
  have hb' : 16*ρ < b/2 := by linarith only [hb]
  have hb₀ : 0 < b/2 := by linarith only [hb,hρ]
  let n (i : ℕ) := count t b i - 2 * count t (b/2) i
  refine ⟨_,(X.tame hν hB ht hρ ha hb').mul (tame_step hν n),?_⟩
  filter_upwards [X.gap ht hρ (show ρ < a by linarith only [ha,hρ]) 0,
    X.gap ht hρ (show ρ < b/2 by linarith only [hb,hρ]) 0] with i hi hj
  have he := (count_add_bounds (t := t) hb₀.le hb₀.le i).1
  rw [add_halves] at he
  have hn : 2 * count t b i = 2 * count t (b/2) i + 2 * (n i + count t (b/2) i) := by
    unfold n
    omega
  dsimp only [row]
  rw [hn,sandwich_right hν (X.bounded i) (X.depends i) (by omega) (by omega),← step_pow,pow_add,mul_assoc]

theorem row_adjoint (a b : ℝ) (i : ℕ) :
    (X.row hν a b i).adjoint = X.turn.row hν b a i :=
  sandwich_adjoint hν (X.bounded i) _ _

include ht in
theorem split_after (hB : Current.BoundedTwist) (hρ : 0 ≤ ρ) (ha : 32*ρ < a) (hb : 16*ρ < b) :
    ∃ S : ℕ → Whole ν →L[ℂ] Whole ν, Tame U S ∧
      ∀ᶠ i in U, X.row hν a b i = step hν ^ count t (a/2) i * S i := by
  obtain ⟨S,hS,h⟩ := X.turn.split_before hν ht hB hρ hb ha
  refine ⟨_,tame_adjoint hS,?_⟩
  filter_upwards [h] with i hi
  rw [← row_adjoint] at hi
  have h₁ := congrArg ContinuousLinearMap.adjoint hi
  rwa [ContinuousLinearMap.adjoint_adjoint,← ContinuousLinearMap.star_eq_adjoint,star_mul,
    ContinuousLinearMap.star_eq_adjoint,step_adjoint,ContinuousLinearMap.star_eq_adjoint] at h₁

/-- Inserting a physical reading before a boxed reading. -/
theorem op_observe (hB : Current.BoundedTwist) (hρ : 0 ≤ ρ) (ha : 16*ρ < a) (hb : 32*ρ < b)
    (hP : Framed (nested U W) t P) (hY : Wave.On (nested U W) P Y) :
    physicalLimit hν hW ht (fun i => X.row hν a b i * lattice ν W Y i) =
      X.op hν hW ht a b * observe hν (nested_le U hW) ht Y := by
  obtain ⟨S,hS,he⟩ := X.split_before hν ht hB hρ ha hb
  exact limit_observe hν hW ht hS (show 0 < b/2 by linarith only [hρ,hb]) he hP hY

/-- Inserting a physical reading after a boxed reading. -/
theorem observe_op (hB : Current.BoundedTwist) (hρ : 0 ≤ ρ) (ha : 32*ρ < a) (hb : 16*ρ < b)
    (hP : Framed (nested U W) t P) (hY : Wave.On (nested U W) P Y) :
    physicalLimit hν hW ht (fun i => lattice ν W Y i * X.row hν a b i) =
      observe hν (nested_le U hW) ht Y * X.op hν hW ht a b := by
  obtain ⟨S,hS,he⟩ := X.split_after hν ht hB hρ ha hb
  exact observe_limit hν hW ht hS (show 0 < a/2 by linarith only [hρ,ha]) he hP hY

end Point

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
