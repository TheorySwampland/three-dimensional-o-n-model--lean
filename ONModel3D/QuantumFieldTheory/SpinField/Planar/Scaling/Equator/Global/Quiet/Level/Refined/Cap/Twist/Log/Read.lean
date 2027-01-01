module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Classify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Book.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Support
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the signed finite table, including the measured
four-corner fees, to a tree with the permitted logarithmic losses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Real Set

variable {k n j N m : ℕ} {s d l e c K : ℝ} {a : ℝ → ℂ}

/-- Bounds after taking the common-package coefficient of the real
table. The two principal disks give the signed difference. -/
structure Read (a : ℝ → ℂ) (s d l e C : ℝ) (k N : ℕ)
    (v : Book.Index k N → ℂ) : Prop where
  cancel : ∑ i, (Book.sign i : ℂ) * v i = 0
  disks : v (.inl true) - v (.inl false) = change a d s
  leaves : ∀ j : Fin (count k N), ‖v (.inr (.inl j))‖ ≤ C * Fan.width k N ^ (d-l)
  nodes : ∀ n : Fin (N+1), ∀ j : Fin (count k n.val),
    ‖v (.inr (.inr ⟨n,j⟩))‖ ≤
      C * Fan.width k n.val ^ (d-l) * (Fan.relative N n.val)^e

theorem Read.tree {v : Book.Index k N → ℂ}
    (h : Read a s d l e K k N v) (hk : 0 < k) :
    ∃ T : Tree k N (change a d s),
      T.Bound (K * Fan.width k 0 ^ (d-l)) (Fan.factor d l) ((1/2:ℝ)^e) := by
  obtain ⟨T,ha,hb⟩ := Book.build _ _ (h.disks.symm.trans (Book.extract h.cancel))
  refine ⟨T,fun j hj => ?_,fun n hn j hj => ?_⟩
  · rw [ha,Book.leaf,dite_eq_left hj]
    exact (h.leaves ⟨j,hj⟩).trans_eq (by rw [Fan.paid hk,← mul_assoc])
  rw [hb,Book.cost,dite_eq_left (And.intro hn hj)]
  have hg := h.nodes ⟨n,Nat.lt_succ_of_le hn⟩ ⟨j,hj⟩
  exact hg.trans_eq (by dsimp only; rw [Fan.paid hk,Fan.geometric,← mul_assoc K])

theorem windows (hk : 0 < k) (hc : c ∈ Ioc (0:ℝ) (1/16))
    (he : 0 < e) (hK : 0 ≤ K)
    (h : ∀ s : ℝ, 0 < |s| → ∀ N : ℕ, 1 ≤ N → Fan.Height k N c |s|⁻¹ →
      ∃ v, Read a s d l e (K * loss |s|⁻¹ m) k N v) :
    Windows a d (Fan.factor d l) := by
  have hp := Fan.positive hk 0
  refine ⟨k,m,c,(1/2:ℝ)^e,K * Fan.width k 0 ^ (d-l),hk,hc,
    ⟨by positivity,rpow_lt_one (by norm_num) (by norm_num) he⟩,by positivity,?_⟩
  intro s hs N hn hu
  obtain ⟨v,hv⟩ := h s hs N hn hu
  rw [mul_right_comm K]
  exact hv.tree hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
