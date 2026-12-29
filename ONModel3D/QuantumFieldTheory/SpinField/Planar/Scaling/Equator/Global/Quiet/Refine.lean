module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Symmetric
import Mathlib.Tactic.Ring

/-! Pair the fine endpoints above each coarse endpoint. Refinement
of their one-step charges leaves a common lower endpoint correction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.ArcLoop
open Loop

variable {K K' : ℕ → ℝ} {n : ℕ}

private theorem advance (K : ℕ → ℝ) (j : ℕ) :
    prefixCost K (j+1) = prefixCost K j + K (j+1) :=
  Finset.sum_Ioc_succ_top (Nat.zero_le j) K

private theorem prefix_refine
    (hr : ∀ k : ℕ, 0 < k → k+2 ≤ 12*n →
      K k = K' (2*k) + 2*K' (2*k+1) + K' (2*k+2)) (m : ℕ) (hm : m+2 ≤ 12*n) :
    prefixCost K m = prefixCost K' (2*m+1) + prefixCost K' (2*m+2) -
      (2*K' 1 + K' 2) := by
  induction m with
  | zero =>
    have hz (F : ℕ → ℝ) : prefixCost F 0 = 0 := by simp [prefixCost]
    rw [Nat.mul_zero,advance K' 1,advance K' 0,hz,hz]
    ring
  | succ m ih =>
    rw [advance,ih (by omega),hr (m+1) (by omega) hm,
      show 2*(m+1) = 2*m+2 by omega,advance K' (2*m+3),advance K' (2*m+2),
      advance K' (2*m+1)]
    ring

private theorem pairs (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ioc (2*a) (2*b), f i =
      ∑ i ∈ Finset.Ioc a b, (f (2*i-1) + f (2*i)) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [show 2*(b+1) = 2*b+1+1 by omega,
      Finset.sum_Ioc_succ_top (by omega : 2*a ≤ 2*b+1),
      Finset.sum_Ioc_succ_top (by omega : 2*a ≤ 2*b),ih,Finset.sum_Ioc_succ_top hb,
      show 2*(b+1)-1 = 2*b+1 by omega,show 2*(b+1) = 2*b+1+1 by omega,add_assoc]

theorem refine_reading (J : ℝ) (hn : 0 < n)
    (hr : ∀ k : ℕ, 0 < k → k+2 ≤ 12*n →
      K k = K' (2*k) + 2*K' (2*k+1) + K' (2*k+2)) :
    reading J K n - reading J K' (2*n) = 16*n*(2*K' 1 + K' 2) := by
  have h (l : ℕ) (hl : l ∈ Finset.Ioc (4*n) (12*n)) :
      prefixCost K (l-2) = prefixCost K' (2*l-1-2) +
        prefixCost K' (2*l-2) - (2*K' 1 + K' 2) := by
    obtain ⟨hl₁,hl₂⟩ := Finset.mem_Ioc.mp hl
    rw [prefix_refine hr _ (by omega),show 2*(l-2)+1 = 2*l-1-2 by omega,
      show 2*(l-2)+2 = 2*l-2 by omega]
  rw [reading,reading,show 4*(2*n) = 2*(4*n) by omega,show 12*(2*n) = 2*(12*n) by omega,
    pairs (fun l => prefixCost K' (l-2)) _ _ (by omega),
    Finset.sum_congr rfl h,Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Ioc,
    show 12*n-4*n = 8*n by omega,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem refine_twin (S : Finset Sweep.Site → ℝ) {d r : ℝ} (h : Gap d r)
    (hn : 0 < n) {k : ℕ} (hk : k+2 ≤ 12*n) :
    twin S d r n k = twin S d r (2*n) (2*k) + 2*twin S d r (2*n) (2*k+1) +
      twin S d r (2*n) (2*k+2) := by
  have hn' : 0 < 2*n := by omega
  let f (j : ℕ) := entropy S d r (j * Loop.arc n)
  let g (j : ℕ) := entropy S d r (j * Loop.arc (2*n))
  have he (j : ℕ) : f j = g (2*j) := by
    dsimp only [f,g]
    rw [Lattice.half_angle,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    ring
  rw [twin_eq S h hn hk,twin_eq S h hn' (by omega : 2*k+2 ≤ 12*(2*n)),
    twin_eq S h hn' (by omega : 2*k+1+2 ≤ 12*(2*n)),
    twin_eq S h hn' (by omega : 2*k+2+2 ≤ 12*(2*n))]
  change 2*f (k+1) - f k - f (k+2) =
    2*g (2*k+1) - g (2*k) - g (2*k+2) +
    2*(2*g (2*k+1+1) - g (2*k+1) - g (2*k+1+2)) +
    (2*g (2*k+2+1) - g (2*k+2) - g (2*k+2+2))
  rw [he,he,he,show 2*(k+1) = 2*k+2 by omega,show 2*(k+2) = 2*k+2+2 by omega,
    show 2*k+1+2 = 2*k+2+1 by omega]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
