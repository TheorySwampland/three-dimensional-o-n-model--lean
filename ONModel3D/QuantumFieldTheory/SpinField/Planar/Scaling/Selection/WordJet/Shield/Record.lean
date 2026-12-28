module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite fine-scale experiment over a recorded step. The observed
path may forget letters and private variables. The estimate is returned
on its marginal, with no factor for the number of observed atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries

/-- A common input experiment for a single path extension. -/
structure Record (O : Type) where
  Ω : Type
  B : Type
  U : Type
  V : Type
  I : Type
  A : Type
  atoms : Finset Ω
  q : Ω → ℝ
  read : Ω → O
  base : Ω → B
  inside : Ω → U
  outside : Ω → V
  gaps : Finset I
  terms : Finset A
  potential : A → Ω → Direction
  tag : A → Option I

variable {O : Type} {s : Finset O} {q : O → ℝ} {z : O → Thread.Chain Direction}
    {k i : ℕ} {M δ H ε : ℝ}

def Raw (s : Finset O) (q : O → ℝ) (z : O → Thread.Chain Direction)
    (i k : ℕ) (M δ : ℝ) : Prop :=
  ∃ e : Record O, (∀ F : O → ℝ, (∑ x ∈ s, q x * F x) =
      ∑ x ∈ e.atoms, e.q x * F (e.read x)) ∧
    e.gaps.card = k+1 ∧ (e.terms.card : ℝ) ≤ M ∧
    Potentials e.atoms e.q e.terms e.potential k M ∧
    Layout e.atoms e.q e.base e.inside e.outside e.gaps e.terms e.tag
      (fun a x => tilt (e.potential a x)) δ ∧
    Box e.atoms e.q e.base e.inside e.outside (density e.terms e.potential)
      (fun x => z (e.read x)) i k δ

theorem cost_bound {n : ℕ} (hn : (n:ℝ) ≤ M) (hk : (k+1:ℝ) ≤ M)
    (h₀ : 2 ≤ M) (h₁ : Real.exp 1 ≤ M) :
    cost n k M ≤ M^(12*k+7) := by
  have hM : 1 ≤ M := by linarith only [h₀]
  have h : (n+1:ℝ) ≤ M^2 := by
    linarith only [hn, hM, mul_le_mul_of_nonneg_right h₀ (zero_le_one.trans hM)]
  have hu := pow_le_pow_left₀ (by positivity) h (k*4+1)
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk (k*4))
    (zero_le_one.trans hM)
  refine (mul_le_mul (mul_le_mul hu hv (by positivity) (by positivity))
    (pow_le_pow_left₀ (Real.exp_pos 1).le h₁ 4) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_mul, ← pow_succ, ← pow_add, ← pow_add]
  congr 1
  omega

/-- Taking H as the reciprocal square root of the real error leaves
one factor of ε. All other losses have fixed degree in M. -/
theorem Raw.bound (h : Raw s q z i k M (ε^2)) (he : 0 < ε) (hu : ε ≤ 1)
    (hk : (k+1:ℝ) ≤ M) (h₀ : 18 ≤ M) (h₁ : Real.exp 1 ≤ M) :
    ∑ x ∈ s, q x * |coeff k ((z x).defect i)| ≤ M^(13*k+9) * ε := by
  obtain ⟨e, hm, hg, hn, hp, hl, hb⟩ := h
  have hM : 2 ≤ M := by linarith only [h₀]
  have hK := cost_one e.terms.card k hp.one
  have hd := hp.separation hl (show k < e.gaps.card by omega) (inv_pos.mpr he)
    (sq_nonneg ε)
  have hε : ε⁻¹*(4*ε^2) = ε*4 := by
    rw [mul_left_comm, sq, ← mul_assoc ε⁻¹, inv_mul_cancel₀ he.ne', one_mul, mul_comm]
  rw [hg, div_inv_eq_mul, hε] at hd
  have ht := hb.transfer hp.nonneg hp.mass hK hp.fourth (sq_nonneg ε)
  rw [hm (fun x => |coeff k ((z x).defect i)|)]
  refine ht.trans ((add_le_add hd le_rfl).trans ?_)
  let C := cost e.terms.card k M
  let P := (2:ℝ)^(k+1)
  have hh : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hv : 1 ≤ P*C := one_le_mul_of_one_le_of_one_le hh hK
  have h₂ := mul_le_of_le_one_left he.le hu
  have h₃ := pow_le_of_le_one he.le hu (by decide : (4:ℕ) ≠ 0)
  have ha : P * (ε * 4 + 8*C*ε) + 2*((ε^2)^2 + 2*ε^2*C) ≤ 18 * (P*C) * ε := by
    have hc : 0 ≤ C := zero_le_one.trans hK
    have hpc : C ≤ P*C := le_mul_of_one_le_left hc hh
    have hpe : P ≤ P*C := le_mul_of_one_le_right (zero_le_one.trans hh) hK
    linarith only [h₃, le_mul_of_one_le_left he.le hv, mul_le_mul_of_nonneg_right h₂ hc,
      mul_le_mul_of_nonneg_right hpc he.le, mul_le_mul_of_nonneg_right hpe he.le]
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ he.le)
  have hc : C ≤ M^(12*k+7) := cost_bound hn hk hM h₁
  refine (mul_le_mul h₀ (mul_le_mul (pow_le_pow_left₀ (by norm_num) hM (k+1)) hc
    (zero_le_one.trans hK) (by positivity)) (zero_le_one.trans hv) (by positivity)).trans_eq ?_
  rw [← pow_add, ← pow_succ']
  congr 1
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
