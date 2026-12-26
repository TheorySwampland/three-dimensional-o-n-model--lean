module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Snapshot
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pay.Definition

/-! Read each later node as the endpoint of its preceding step and apply
the repair estimate. Dyadic field amplification holds at every snapshot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready

open MeasureTheory Four.Stream
open Regime (C b R)
open Leaf (Side)

variable {N : ℕ+} {V E : Type}
  {G : Graph N V E} {v : E → ℝ} {t : ℝ} {n : ℕ}

variable [Fintype V] [Fintype E]

theorem gain_pow (G : Graph N V E) (v : E → ℝ) {s : ℝ} (hs : 0 < s)
    (z : Snapshot N V E) (l : ℕ) :
    4^l * G.gain v s z ≤ G.gain (fun e => 2^l*v e) s z := by
  induction l with
  | zero => simp
  | succ l ih =>
    simp only [pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    exact Leaf.gain_double G.u G.v (Difference.amp_nonneg G z.1)
      (fun e => 2^l*v e) hs (show 0 ≤ G.T z.1 s z.2 true from fun _ => norm_nonneg _)

variable [DecidableEq V] [DecidableEq E] {j : Fin (2*n)}

theorem repair (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hd : Fill.Degree G) (hr : ∀ e, Radial.Control G v (2*n) (Ito.size (b t) n) e)
    (hj : j ∈ Ito.later n) :
    Tilted.gain G v ≤ (∫ ω, G.gain v (Ito.time (b t) n j.val) (now ω j.val) ∂law G v t n) +
      Pay.start N G.β t (Ito.time (b t) n j.val) (Fintype.card (Side E)) := by
  let k : Fin (2*n) := ⟨j.val - 1, (Nat.sub_le j.val 1).trans_lt j.isLt⟩
  have hk : k.val + 1 = j.val := Nat.sub_add_cancel (hn.trans_le (Ito.mem_later.mp hj))
  have hs : Polar.time (Ito.size (b t) n) k = Ito.time (b t) n j.val := by
    rw [← hk, Polar.time, Ito.time, Nat.cast_add, Nat.cast_one]
  have hm : ((2*n:ℕ):ℝ)*Ito.size (b t) n ≤ Buffer.threshold G.β :=
    (Ito.time_last (b t) hn).le.trans r.buffer
  have hT : ∀ᵐ ω ∂law G v t n, ∀ i : Side E,
      Damage.radius G (Polar.time (Ito.size (b t) n) k) i (now ω (k.val+1)) ∈ Set.Icc (1/2:ℝ) 2 := by
    rw [hs,hk]
    exact radius r hv hn hj
  have he := Repair.bound_law (valid r hv hn) hd hr hm (reject r hv hn hr) k hT
  rw [hs,hk] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready
end
