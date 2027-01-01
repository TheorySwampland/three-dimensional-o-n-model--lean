module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Book.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rebuild the tree after taking a linear measurement of its total.
Only terminal and charge coefficients have to be defined. No limit
of a single intermediate clipped prefix is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Book

open Finset Real

variable {k N : ℕ} {x : ℂ} {a : ℝ → ℂ} {d e c K : ℝ}

def branch (N : ℕ) (leaf : ℕ → ℂ) (fee : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0,j => leaf j - fee N j
  | n+1,j => branch N leaf fee n (2*j) + branch N leaf fee n (2*j+1) - fee (N-(n+1)) j

def incoming (N : ℕ) (leaf : ℕ → ℂ) (fee : ℕ → ℕ → ℂ) (n : ℕ) :=
  branch N leaf fee (N-n)

def clipped (N : ℕ) (leaf : ℕ → ℂ) (fee : ℕ → ℕ → ℂ) (n j : ℕ) :=
  incoming N leaf fee n j + fee n j

variable (leaf : ℕ → ℂ) (fee : ℕ → ℕ → ℂ)

theorem terminal (N j : ℕ) : clipped N leaf fee N j = leaf j := by
  rw [clipped,incoming,tsub_self,branch,sub_add_cancel]

theorem split {n : ℕ} (hn : n < N) (j : ℕ) :
    clipped N leaf fee n j =
      incoming N leaf fee (n+1) (2*j) + incoming N leaf fee (n+1) (2*j+1) := by
  unfold clipped incoming
  rw [show N-n = (N-(n+1))+1 by omega,branch,show N-(N-(n+1)+1) = n by omega,sub_add_cancel]

theorem build (hx : x = total k N leaf fee) :
    ∃ T : Tree k N x, (∀ j, T.clipped N j = leaf j) ∧ (∀ n j, T.charge n j = fee n j) := by
  let y := ∑ j ∈ range (count k 0), incoming N leaf fee 0 j
  let T : Tree k N y := ⟨incoming N leaf fee,clipped N leaf fee,rfl,
    fun _ hn j _ => split leaf fee hn j⟩
  have ht (j : ℕ) : T.clipped N j = leaf j := terminal leaf fee N j
  have hf (n j : ℕ) : T.charge n j = fee n j := add_sub_cancel_left ..
  have he : x = y := hx.trans ((congr (fun j _ => ht j) (fun n _ j _ => hf n j)).symm.trans
    (identity T).symm)
  rw [he]
  exact ⟨T,ht,hf⟩

theorem windows (hk : 0 < k) (hc : 0 < c) (he : 0 < e)
    (hK : 0 ≤ K) (l : ℝ)
    (h : ∀ s : ℝ, 0 < |s| → ∀ N, Fan.Height k N c |s|⁻¹ →
      ∃ (f : ℕ → ℂ) (g : ℕ → ℕ → ℂ),
        change a d s = total k N f g ∧
        (∀ j < count k N, ‖f j‖ ≤ K * Fan.width k N ^ (d-l)) ∧
        (∀ n ≤ N, ∀ j < count k n, ‖g n j‖ ≤
            K * Fan.width k n ^ (d-l) * (Fan.relative N n)^e)) :
    Windows a d (Fan.factor d l) := by
  obtain ⟨N,hN,R,hR,hs⟩ := Fan.depth hk hc
  have hp := Fan.positive hk 0
  refine ⟨k,N,hN,(1/2:ℝ)^e,⟨by positivity,rpow_lt_one (by norm_num) (by norm_num) he⟩,
    K * Fan.width k 0 ^ (d-l),by positivity,R,hR,fun s h₀ => ?_⟩
  obtain ⟨f,g,hf,ht,hq⟩ := h s (hR.trans_le h₀) (N s) (hs s h₀)
  obtain ⟨T,ha,hb⟩ := build f g hf
  refine ⟨T,fun j hj => ?_,fun n hn j hj => ?_⟩
  · rw [ha]
    exact (ht j hj).trans_eq (by rw [Fan.paid hk,← mul_assoc])
  rw [hb]
  exact (hq n hn j hj).trans_eq (by rw [Fan.paid hk,Fan.geometric,← mul_assoc K])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Book
end
