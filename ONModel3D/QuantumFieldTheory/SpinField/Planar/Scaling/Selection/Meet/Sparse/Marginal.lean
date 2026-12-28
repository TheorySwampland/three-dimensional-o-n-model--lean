module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Kernel
import Mathlib.Tactic.Ring

/-! Local prefixes and their extensions. A single good path will retain
every positive local ratio required by both laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open scoped Classical

/-- A local record of a complete path. The fiber identities are for the
two *true* path laws. Only their sum is needed to trim the common set. -/
structure Marginal (P : Pair) where
  data : Pair
  read : P.Ω → data.Ω
  maps : ∀ x ∈ P.atoms, read x ∈ data.atoms
  law : ∀ y ∈ data.atoms,
    ∑ x ∈ P.atoms with read x = y, (P.p x + P.q x) = data.p y + data.q y

namespace Marginal

variable {P : Pair} (R : Marginal P) {τ : ℝ} {x : P.Ω}

def rejected (τ : ℝ) (x : P.Ω) : ℝ := if R.read x ∈ R.data.bad τ then 1 else 0

theorem nonneg (τ : ℝ) (x : P.Ω) : 0 ≤ R.rejected τ x := by
  unfold rejected
  split <;> simp

theorem accepted (hx : x ∈ P.atoms) (he : R.read x ∉ R.data.bad τ) :
    0 < R.data.p (R.read x) ∧ 0 < R.data.q (R.read x) ∧
    |log (R.data.p (R.read x) / R.data.q (R.read x))| ≤ τ :=
  of_not_not fun h => he (mem_filter.mpr ⟨R.maps x hx, h⟩)

theorem rejected_mass (τ : ℝ) :
    (∑ x ∈ P.atoms, (P.p x + P.q x) * R.rejected τ x) = R.data.mass τ := by
  rw [← sum_fiberwise_of_maps_to R.maps]
  unfold Pair.mass Pair.bad
  rw [sum_filter]
  refine sum_congr rfl fun y hy => ?_
  have hs (x : P.Ω) (hx : x ∈ P.atoms.filter (fun x => R.read x = y)) :
      R.rejected τ x = if y ∈ R.data.bad τ then 1 else 0 := by
    rw [rejected, (mem_filter.mp hx).2]
  rw [sum_congr rfl (fun x hx => by rw [hs x hx]), ← sum_mul, R.law y hy]
  simp only [Pair.bad, mem_filter, hy, true_and, mul_ite, mul_one, mul_zero]

end Marginal

/-- The top record or one local transition. The latter is reconstructed
from the new local joint law and the local prefix law. For the top record
the local prefix can be the trivial one-atom law. -/
structure Transition (P : Pair) where
  joint : Marginal P
  prior : Marginal P

namespace Transition

variable {P : Pair} (T : Transition P) {τ : ℝ} {x : P.Ω}

def good (τ : ℝ) (x : P.Ω) : Prop :=
  T.joint.read x ∉ T.joint.data.bad τ ∧ T.prior.read x ∉ T.prior.data.bad τ

def cost (τ : ℝ) (x : P.Ω) := T.joint.rejected τ x + T.prior.rejected τ x

def left (x : P.Ω) :=
  T.joint.data.p (T.joint.read x) / T.prior.data.p (T.prior.read x)

def right (x : P.Ω) :=
  T.joint.data.q (T.joint.read x) / T.prior.data.q (T.prior.read x)

def increment (x : P.Ω) :=
  log (T.joint.data.p (T.joint.read x) / T.joint.data.q (T.joint.read x)) -
  log (T.prior.data.p (T.prior.read x) / T.prior.data.q (T.prior.read x))

theorem left_nonneg (hx : x ∈ P.atoms) : 0 ≤ T.left x :=
  div_nonneg (T.joint.data.left _ (T.joint.maps x hx))
    (T.prior.data.left _ (T.prior.maps x hx))

theorem right_nonneg (hx : x ∈ P.atoms) : 0 ≤ T.right x :=
  div_nonneg (T.joint.data.right _ (T.joint.maps x hx))
    (T.prior.data.right _ (T.prior.maps x hx))

theorem cost_nonneg (τ : ℝ) (x : P.Ω) : 0 ≤ T.cost τ x :=
  add_nonneg (T.joint.nonneg τ x) (T.prior.nonneg τ x)

theorem charge (he : ¬ T.good τ x) : 1 ≤ T.cost τ x := by
  by_cases h : T.joint.read x ∈ T.joint.data.bad τ
  · have h₁ : T.joint.rejected τ x = 1 := ite_eq_left h
    rw [cost, h₁]
    exact le_add_of_nonneg_right (T.prior.nonneg _ _)
  have h₂ : T.prior.rejected τ x = 1 :=
    ite_eq_left (of_not_not fun hh => he ⟨h, hh⟩)
  rw [cost, h₂]
  exact le_add_of_nonneg_left (T.joint.nonneg _ _)

theorem log_increment (hx : x ∈ P.atoms) (he : T.good τ x) :
    0 < T.left x ∧ 0 < T.right x ∧
      log (T.left x / T.right x) = T.increment x ∧ |T.increment x| ≤ 2*τ := by
  obtain ⟨ha, hb, h₁⟩ := T.joint.accepted hx he.1
  obtain ⟨hc, hd, h₂⟩ := T.prior.accepted hx he.2
  have hl := div_pos ha hc
  have hr := div_pos hb hd
  refine ⟨hl, hr, ?_, (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)⟩
  rw [left, right, increment, log_div hl.ne' hr.ne', log_div ha.ne' hc.ne',
    log_div hb.ne' hd.ne', log_div ha.ne' hb.ne', log_div hc.ne' hd.ne']
  ring

end Transition

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
