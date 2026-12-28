module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Estimate
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import Mathlib.Tactic.Positivity

/-! Graph component estimates in a weighted supremum norm and
in every space of homogeneous coefficients over it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

open Asymptotics Real Filter Finset

variable {Ω E T R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The observation includes the table weight. Each graph, scale,
template label and component can be encoded in a single index. -/
structure Space (Ω T R : Type*) [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup R] [NormedSpace ℝ R] where
  size : Ω → ℝ
  nonneg : ∀ x, 0 ≤ size x
  read : Ω → T →L[ℝ] R
  contract : ∀ x, ‖read x‖ ≤ 1
  norming : ∀ (v : T) (d : ℝ), 0 ≤ d → (∀ x, ‖read x v‖ ≤ d) → ‖v‖ ≤ d
  mask : ℝ → T →L[ℝ] T
  project : ∀ L x v, read x (mask L v) = if size x ≤ L then read x v else 0

abbrev Coeff (E T : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (i : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin i => E) T

namespace Space

variable (X : Space Ω T R)

/-- The component bounds also determine the operator norm at each
degree. The resulting mask is postcomposition with the same cutoff. -/
def degree (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (i : ℕ) :
    Space Ω (Coeff E T i) (Coeff E R i) where
  size := X.size
  nonneg := X.nonneg
  read x := ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _ (X.read x)
  contract x := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    exact ((X.read x).norm_compContinuousMultilinearMap_le f).trans
      (mul_le_mul_of_nonneg_right (X.contract x) (norm_nonneg _))
  norming f d hd hb := by
    apply ContinuousMultilinearMap.opNorm_le_bound hd
    intro y
    exact X.norming _ _ (by positivity) fun x =>
      ((X.read x).compContinuousMultilinearMap f).le_of_opNorm_le (hb x) y
  mask L := ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _ (X.mask L)
  project L x f := by
    ext y
    change X.read x (X.mask L (f y)) = _
    rw [X.project]
    split <;> rfl

theorem mask_bound {v : T} {L d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ x, X.size x ≤ L → ‖X.read x v‖ ≤ d) : ‖X.mask L v‖ ≤ d := by
  apply X.norming _ _ hd
  intro x
  rw [X.project]
  split
  · exact hb _ ‹_›
  · rwa [norm_zero]

theorem contraction (L : ℝ) : ‖X.mask L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  refine X.mask_bound (by positivity) fun x _ => ?_
  exact ((X.read x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (X.contract x) (norm_nonneg _))

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ}

/-- Graph cutoff in units of the logarithmic window. -/
def cut (a : ι → ℝ) (B : ℕ) (s : ι) := X.mask (B * window a s)

theorem continuous (l : Filter ι) (a : ι → ℝ) (B : ℕ) :
    X.cut a B =O[l] fun _ => (1:ℝ) :=
  IsBigO.of_norm_eventuallyLE (Eventually.of_forall fun _ => X.contraction _)

theorem degree_cut (a : ι → ℝ) (B : ℕ) (raw : ι → FormalMultilinearSeries ℝ E T)
    (s : ι) (i : ℕ) :
    (X.degree E i).cut a B s (raw s i) = restrict (X.cut a B) raw s i := rfl

end Space

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
