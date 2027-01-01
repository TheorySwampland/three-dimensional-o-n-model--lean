module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Product
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! It suffices to control the responses to fixed admissible
multipliers. Each derivative of the gate is a bounded linear
combination of two of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Leibniz

open QFTInfra.Foundation (Point)
open scoped ContDiff

variable {x : Point 2} {f g : Point 2 → ℝ} {j n : ℕ}
    {ι : Type*} {S : Finset ι} {U V : ι → Point 2 → ℝ}

variable {C A : ℝ} {T : (ι → ℝ) → Prop}

theorem smooth_of_fixed (h : ∀ c, ContDiff ℝ ∞ (fixed S c V)) :
    Smooth S V := by
  classical
  intro i hi
  have he : fixed S (fun j => if i = j then 1 else 0) V = V i := by
    funext y
    simp [fixed,ite_mul,hi]
  rw [← he]
  exact h _

theorem fixed_combination (h : Smooth S V) (c d : ι → ℝ)
    (x : Point 2) (B : Fin n → Point 2) (C : ℝ) :
    iteratedFDeriv ℝ n (fixed S (fun i => C*(c i+d i)) V) x B =
      C*(iteratedFDeriv ℝ n (fixed S c V) x B + iteratedFDeriv ℝ n (fixed S d V) x B) := by
  have he : fixed S (fun i => C*(c i+d i)) V = C • (fixed S c V + fixed S d V) := by
    funext y
    simp only [fixed,Pi.smul_apply,Pi.add_apply,smul_eq_mul,add_mul,
      mul_assoc,Finset.sum_add_distrib,Finset.mul_sum,mul_add]
  rw [he,iteratedFDeriv_const_smul_apply (f := fixed S c V + fixed S d V)
    ((contDiff_infty.mp ((smooth_fixed h c).add (smooth_fixed h d)) n).contDiffAt),
    iteratedFDeriv_add_apply (contDiff_infty.mp (smooth_fixed h c) n).contDiffAt
      (contDiff_infty.mp (smooth_fixed h d) n).contDiffAt]
  rfl

def Controlled (T : (ι → ℝ) → Prop) (U : ι → Point 2 → ℝ) (x : Point 2) (n : ℕ) (C : ℝ) :=
  ∀ j ≤ n, ∀ B : Fin j → Point 2, (∀ i, ‖B i‖ ≤ 1) →
    ∃ c d, T c ∧ T d ∧ ∀ i, iteratedFDeriv ℝ j (U i) x B = C*(c i+d i)

def Priced (T : (ι → ℝ) → Prop) (S : Finset ι) (V : ι → Point 2 → ℝ)
    (x : Point 2) (n : ℕ) (A : ℝ) :=
  ∀ c, T c → ∀ j ≤ n, ∀ D : Fin j → Point 2, (∀ i, ‖D i‖ ≤ 1) →
    |iteratedFDeriv ℝ j (fixed S c V) x D| ≤ A

theorem combine (hC : 0 ≤ C) (hU : Controlled T U x n C) (hs : Smooth S U)
    (hV : Priced T S V x n A) (ht : Smooth S V)
    (B : Fin n → Point 2) (hB : ∀ i, ‖B i‖ ≤ 1) :
    |iteratedFDeriv ℝ n (pairing S U V) x B| ≤ 2^n*(C*(A+A)) := by
  refine bound hs ht ?_ B hB
  intro j k hj D hD E hE
  obtain ⟨c,d,hc,hd,h⟩ := hU j (by omega) D hD
  rw [funext h,fixed_combination ht,abs_mul,abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (hV c hc k (by omega) E hE) (hV d hd k (by omega) E hE))) hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Leibniz
end
