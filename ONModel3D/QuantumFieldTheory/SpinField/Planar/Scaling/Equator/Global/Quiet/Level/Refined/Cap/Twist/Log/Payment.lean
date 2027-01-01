module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Read
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Lorentz fee and the normalization radius combine into
the required twist power. Both real quadratures have already
been included in the input bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Real Set

variable {k n j N m : ℕ} {s d l e c K L σ : ℝ} {a : ℝ → ℂ}
    {v : Book.Index k N → ℂ}

def payment (L σ d l w r : ℝ) :=
  2 * r * (Sheet.size L*w)^d * exp (l*|σ*log w|)

def constant (L d K : ℝ) := 2*K*(Sheet.size L)^d

theorem nonneg (hL : 0 ≤ L) (d : ℝ) (hK : 0 ≤ K) : 0 ≤ constant L d K := by
  have hp := Sheet.size_pos hL
  unfold constant
  positivity

theorem pay (hs : |σ| = 1) (hk : 0 < k) (hw : Fan.width k 0 ≤ 1)
    (hL : 0 ≤ L) (n : ℕ) (d l r : ℝ) :
    payment L σ d l (Fan.width k n) r = constant L d r * Fan.width k n^(d-l) := by
  have ht : Fan.width k n ∈ Ioc (0:ℝ) 1 :=
    ⟨Fan.positive hk n,(Fan.narrower hk n).trans hw⟩
  rw [payment,mul_assoc,Sheet.unit_fee hs ht hL,constant,mul_assoc (2*r)]

/-- The physical inequalities as read by a single primary at the
common enclosing radius. -/
structure Panel (k N : ℕ) (L σ d l e C : ℝ) (v : Book.Index k N → ℂ) : Prop where
  cancel : ∑ i, (Book.sign i : ℂ) * v i = 0
  leaves : ∀ j : Fin (count k N),
    ‖v (.inr (.inl j))‖ ≤ payment L σ d l (Fan.width k N) C
  nodes : ∀ n : Fin (N+1), ∀ j : Fin (count k n.val),
    ‖v (.inr (.inr ⟨n,j⟩))‖ ≤ payment L σ d l (Fan.width k n.val) (C * (Fan.relative N n.val)^e)

theorem Panel.read (h : Panel k N L σ d l e K v) (hk : 0 < k)
    (hs : |σ| = 1) (hL : 0 ≤ L) (hw : Fan.width k 0 ≤ 1)
    (he : v (.inl true) - v (.inl false) = change a d s) :
    Read a s d l e (constant L d K) k N v := by
  refine ⟨h.cancel,he,fun j => (h.leaves j).trans_eq (pay hs hk hw hL _ _ _ _),fun n j => ?_⟩
  refine (h.nodes n j).trans_eq ?_
  rw [pay hs hk hw hL,constant,constant]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
