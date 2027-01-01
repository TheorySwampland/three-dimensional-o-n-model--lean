module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Partial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! A Leibniz bound for finite pairings. Differentiated weights must
remain inside the signed sum, so the coefficient norm is never
replaced by a sum of absolute values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Leibniz

open QFTInfra.Foundation (Point)
open scoped ContDiff

variable {x : Point 2} {f g : Point 2 → ℝ} {j n : ℕ}
    {ι : Type*} {S : Finset ι} {U V : ι → Point 2 → ℝ}

def pairing (S : Finset ι) (U V : ι → Point 2 → ℝ) (x : Point 2) :=
  ∑ i ∈ S, U i x * V i x

def fixed (S : Finset ι) (c : ι → ℝ) (V : ι → Point 2 → ℝ) (x : Point 2) :=
  ∑ i ∈ S, c i * V i x

def differentiate (U : ι → Point 2 → ℝ) (v : Point 2) :=
  fun i => partialAt (U i) v

def Smooth (S : Finset ι) (U : ι → Point 2 → ℝ) :=
  ∀ i ∈ S, ContDiff ℝ ∞ (U i)

theorem Smooth.step (h : Smooth S U) (v : Point 2) : Smooth S (differentiate U v) :=
  fun i hi => partial_smooth (h i hi) v

theorem smooth_fixed (h : Smooth S V) (c : ι → ℝ) :
    ContDiff ℝ ∞ (fixed S c V) :=
  ContDiff.sum fun i hi => contDiff_const.mul (h i hi)

theorem smooth_pairing (hU : Smooth S U) (hV : Smooth S V) :
    ContDiff ℝ ∞ (pairing S U V) :=
  ContDiff.sum fun i hi => (hU i hi).mul (hV i hi)

theorem fixed_step (hV : Smooth S V) (v : Point 2) (c : ι → ℝ) :
    partialAt (fixed S c V) v = fixed S c (differentiate V v) := by
  unfold fixed
  rw [partial_sum (U := fun i x => c i * V i x)
    (fun i hi => contDiff_const.mul (hV i hi))]
  funext x
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [partial_mul contDiff_const (hV i hi)]
  simp only [differentiate,partialAt,fderiv_const_apply,_root_.zero_apply,mul_zero,add_zero]

theorem pairing_step (hU : Smooth S U) (hV : Smooth S V) (v : Point 2) :
    partialAt (pairing S U V) v =
      pairing S U (differentiate V v) + pairing S (differentiate U v) V := by
  unfold pairing
  rw [partial_sum (U := fun i x => U i x * V i x)
    (fun i hi => (hU i hi).mul (hV i hi))]
  funext x
  rw [Pi.add_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [partial_mul (hU i hi) (hV i hi),mul_comm (V i x)]
  rfl

def Mixed (S : Finset ι) (U V : ι → Point 2 → ℝ) (x : Point 2) (n : ℕ) (C : ℝ) :=
  ∀ j k : ℕ, j+k ≤ n → ∀ A : Fin j → Point 2, (∀ i, ‖A i‖ ≤ 1) →
    ∀ B : Fin k → Point 2, (∀ i, ‖B i‖ ≤ 1) →
      |iteratedFDeriv ℝ k
        (fixed S (fun i => iteratedFDeriv ℝ j (U i) x A) V) x B| ≤ C

theorem unit_snoc {v : Point 2} (hv : ‖v‖ ≤ 1) {A : Fin j → Point 2}
    (hA : ∀ i, ‖A i‖ ≤ 1) : ∀ i, ‖(Fin.snoc A v : Fin (j+1) → Point 2) i‖ ≤ 1 := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using hv
  | cast i => simpa using hA i

variable {C : ℝ}

theorem Mixed.left (h : Mixed S U V x (n+1) C) (hU : Smooth S U) {v : Point 2}
    (hv : ‖v‖ ≤ 1) : Mixed S (differentiate U v) V x n C := by
  intro j k hj A hA B hB
  have he : fixed S (fun i => iteratedFDeriv ℝ j (differentiate U v i) x A) V =
      fixed S (fun i => iteratedFDeriv ℝ (j+1) (U i) x (Fin.snoc A v)) V := by
    funext y
    exact Finset.sum_congr rfl fun i hi => congrArg (· * V i y) (partial_last (hU i hi) x v A)
  rw [he]
  exact h _ _ (by omega) _ (unit_snoc hv hA) B hB

theorem Mixed.right (h : Mixed S U V x (n+1) C) (hV : Smooth S V) {v : Point 2}
    (hv : ‖v‖ ≤ 1) : Mixed S U (differentiate V v) x n C := by
  intro j k hj A hA B hB
  rw [← fixed_step hV,partial_last (smooth_fixed hV _)]
  exact h _ _ (by omega) A hA _ (unit_snoc hv hB)

theorem bound (hU : Smooth S U) (hV : Smooth S V)
    (h : Mixed S U V x n C) (A : Fin n → Point 2) (hA : ∀ i, ‖A i‖ ≤ 1) :
    |iteratedFDeriv ℝ n (pairing S U V) x A| ≤ 2^n*C := by
  induction n generalizing U V with
  | zero =>
    rw [pow_zero,one_mul]
    exact h 0 0 le_rfl A hA A hA
  | succ n ih =>
    have h₁ := hV.step (A (Fin.last n))
    have h₂ := hU.step (A (Fin.last n))
    have ha : ∀ i, ‖Fin.init A i‖ ≤ 1 := fun i => hA i.castSucc
    rw [partial_first (smooth_pairing hU hV),pairing_step hU hV,
      iteratedFDeriv_add_apply ((contDiff_infty.mp (smooth_pairing hU h₁) n).contDiffAt)
        ((contDiff_infty.mp (smooth_pairing h₂ hV) n).contDiffAt),
      _root_.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add
      (ih hU h₁ (h.right hV (hA _)) _ ha) (ih h₂ hV (h.left hU (hA _)) _ ha)).trans_eq
      (by rw [pow_succ]; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Leibniz
end
