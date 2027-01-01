module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Payment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a fixed depth the principal disks may be read with an
arbitrarily small error. Absorb it in the first terminal increment.
Neither a limiting table nor a choice of simultaneous limits is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Real Set Finset

variable {k N m : ℕ} {s d l e c K L σ : ℝ} {a : ℝ → ℂ}

def Approximate (a : ℝ → ℂ) (s : ℝ) (k N : ℕ) (L σ d l e C : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ v, Panel k N L σ d l e C v ∧
    ‖v (.inl true) - v (.inl false) - change a d s‖ ≤ ε

theorem Approximate.read (h : Approximate a s k N L σ d l e K)
    (hs : |σ| = 1) (hk : 0 < k) (hw : Fan.width k 0 ≤ 1) (hL : 0 ≤ L) (hK : 0 < K) :
    ∃ v, Read a s d l e (2*constant L d K) k N v := by
  classical
  let ε := payment L σ d l (Fan.width k N) K
  have hp : 0 < ε := by
    have hs' := Sheet.size_pos hL
    have hf := Fan.positive hk N
    unfold ε payment
    positivity
  obtain ⟨v,hv,he⟩ := h ε hp
  let z := change a d s - (v (.inl true) - v (.inl false))
  have hz : ‖z‖ ≤ ε := (norm_sub_rev ..).trans_le he
  let i₀ : Fin (count k N) := ⟨0,by unfold count; positivity⟩
  let f (i : Book.Index k N) :=
    v i + (if i = .inl true then z else 0) + (if i = .inr (.inl i₀) then z else 0)
  have hf : Panel k N L σ d l e (2*K) f := by
    constructor
    · simp only [f,mul_add,sum_add_distrib]
      rw [hv.cancel]
      simp [mul_ite,Book.sign]
    · intro j
      have ht : ‖if j = i₀ then z else (0:ℂ)‖ ≤ ε := by
        split
        · exact hz
        simpa using hp.le
      simp only [f,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,ite_false,add_zero]
      refine (norm_add_le ..).trans ((add_le_add (hv.leaves j) ht).trans_eq ?_)
      unfold ε payment
      ring
    intro n j
    simp only [f,reduceCtorEq,Sum.inr.injEq,ite_false,add_zero]
    refine (hv.nodes n j).trans ?_
    have h₀ := (Fan.relative_mem N n.val).1
    have h₁ := Fan.positive hk n.val
    have h₂ := Sheet.size_pos hL
    have hp' : 0 ≤ payment L σ d l (Fan.width k n.val) (K * Fan.relative N n.val ^ e) := by
      unfold payment
      positivity
    unfold payment at hp' ⊢
    linarith only [hp']
  have hd : f (.inl true) - f (.inl false) = change a d s := by
    simp [f,z]
    ring
  exact ⟨f,by simpa only [constant,mul_assoc] using hf.read hk hs hL hw hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
