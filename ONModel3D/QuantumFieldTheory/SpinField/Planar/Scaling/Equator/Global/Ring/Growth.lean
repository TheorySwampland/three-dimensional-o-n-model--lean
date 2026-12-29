module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Growth.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Growth.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sum of the charges is taken on a single enlargement. No bound
depends on the length of the opposite test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Growth

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Reach

variable {S : Finset Sweep.Site → ℝ} {w l h K : ℝ} {T : Set ℂ}

theorem Vertical.cover (hv : Vertical S K) (hw : 0 < w) (hl : w ≤ l)
    (ht : Sweep.Window T) (hd : ∀ z ∈ T, z.re < -l) (n : ℕ) :
    ∃ P : Set ℂ, Cover w (2^n * w) P ∧ charge S P (block w (-l) 0) T ≤ ((n:ℝ)+1)*K := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,Nat.cast_zero,zero_add,one_mul]
    exact ⟨_,Growth.first hw,hv.first hw hl ht hd⟩
  | succ n ih =>
    obtain ⟨P,hp,hc⟩ := ih
    rw [show (2:ℝ)^(n+1)*w = 2*(2^n*w) by ring,Nat.cast_succ]
    refine ⟨_,hp.next hw,?_⟩
    rw [chain_left S hp.window (window_block ..) (window_block ..) ht]
    linarith only [hc,hv.next hw hl ht hd hp]

theorem Vertical.bound (hv : Vertical S K) (hs : Submodular S) (hk : 0 ≤ K)
    (hw : 0 < w) (hl : w ≤ l) (hh : 0 < h) (ht : Sweep.Window T)
    (hd : ∀ z ∈ T, z.re < -l) :
    charge S (block w 0 h) (block w (-l) 0) T ≤ 2*K*(1+Real.log (1+h/w)) := by
  obtain ⟨n,hn,hcount⟩ := count hw hh
  obtain ⟨P,hp,hb⟩ := hv.cover hw hl ht hd n
  refine (enlarge hs (window_block ..) (window_block ..) ht hp.window ?_ ?_).trans
    (hb.trans ?_)
  · rintro z ⟨hz,hx,hy⟩
    exact hp.inner ⟨hz,hx.trans_le hn,hy⟩
  · exact Set.disjoint_left.mpr fun z hz ht' => by
      linarith only [(hp.outer hz).1,hd z ht',hl,hw]
  · linarith only [mul_le_mul_of_nonneg_right hcount hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Growth
end
