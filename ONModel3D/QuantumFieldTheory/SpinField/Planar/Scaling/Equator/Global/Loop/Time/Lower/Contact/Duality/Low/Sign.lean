module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Compress
import Mathlib.Tactic.Ring

/-! The sign of a bit exchanges the two averaging projections. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Low

open Matrix UniqueCFT.Entropy
open Light
open Light.Edge (average average_apply flip_apply flipMatrix swap_eq_onRegion regionHom_apply)
open scoped Matrix.Norms.L2Operator

variable {α : Type*} [DecidableEq α]

private def parity (b : Bool) : ℂ := if b then -1 else 1

def signMatrix (i : α) : Matrix (Pattern {i}) (Pattern {i}) ℂ :=
  Matrix.diagonal (fun p => parity (p ⟨i, Finset.mem_singleton_self i⟩))

def averageMatrix (i : α) : Matrix (Pattern {i}) (Pattern {i}) ℂ :=
  (1/2 : ℂ) • (1 + flipMatrix (Finset.mem_singleton_self i))

@[expose] def sign {s : Finset α} {i : α} (hi : i ∈ s) :
    EuclideanSpace ℂ (Pattern s) →L[ℂ] EuclideanSpace ℂ (Pattern s) :=
  Wave.onRegion (Finset.singleton_subset_iff.mpr hi) (signMatrix i)

theorem average_region {s : Finset α} {i : α} (hi : i ∈ s) :
    average hi = Wave.onRegion (Finset.singleton_subset_iff.mpr hi) (averageMatrix i) := by
  let hs : {i} ⊆ s := Finset.singleton_subset_iff.mpr hi
  change average hi = Wave.onRegion hs (averageMatrix i)
  rw [averageMatrix, ← regionHom_apply, map_smul, map_add, map_one, regionHom_apply,
    ← swap_eq_onRegion, Edge.average]

private theorem sign_diagonal {s : Finset α} {i : α} (hi : i ∈ s) :
    sign hi = Matrix.toEuclideanCLM (n := Pattern s) (𝕜 := ℂ) (Matrix.diagonal (fun p : Pattern s => parity (p ⟨i, hi⟩))) := by
  let hs : {i} ⊆ s := Finset.singleton_subset_iff.mpr hi
  change Wave.onRegion hs (signMatrix i) = _
  rw [Wave.onRegion]
  apply congrArg (Matrix.toEuclideanCLM (n := Pattern s) (𝕜 := ℂ))
  ext p q
  by_cases hpq : p = q
  · subst q
    simp [signMatrix, Matrix.one_apply, Wave.restrictBits]
  · have hjoin (h : Wave.restrictBits hs p = Wave.restrictBits hs q) :
        Wave.rest {i} p ≠ Wave.rest {i} q := by
      intro h'
      let e := split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hs)
      exact hpq (e.injective (Prod.ext h h'))
    by_cases h : Wave.restrictBits hs p = Wave.restrictBits hs q
    · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply, hjoin h]
    · simp [signMatrix, Matrix.diagonal_apply_ne _ hpq, Matrix.diagonal_apply_ne _ h]

private theorem sign_apply {s : Finset α} {i : α} (hi : i ∈ s)
    (x : EuclideanSpace ℂ (Pattern s)) (p : Pattern s) :
    (sign hi x).ofLp p = parity (p ⟨i, hi⟩) * x.ofLp p := by
  rw [sign_diagonal, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

theorem sign_norm {s : Finset α} {i : α} (hi : i ∈ s) : ‖sign hi‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_congr rfl fun p _ => ?_).le
  rw [sign_apply, norm_mul]
  cases p ⟨i, hi⟩ <;> simp [parity]

theorem average_sign {s : Finset α} {i : α} (hi : i ∈ s) :
    average hi + sign hi * average hi * sign hi = 1 := by
  ext x q
  change (average hi x).ofLp q + (sign hi (average hi (sign hi x))).ofLp q = x.ofLp q
  rw [average_apply, sign_apply, average_apply, sign_apply, sign_apply, flip_apply, ite_eq_left rfl]
  cases q ⟨i, hi⟩ <;> simp [parity] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Low
end
