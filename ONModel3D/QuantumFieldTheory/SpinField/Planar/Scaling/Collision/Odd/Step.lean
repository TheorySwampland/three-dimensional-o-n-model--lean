module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Step.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Ready
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Front
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Step

/-! For an exterior target the negative legs at distance B pay exactly
the normalizing factor. Only the interior negative legs retain their
own scale in the bound and in the quadratic error of one insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter Replica
open Free (Legs)
open Probe (assign_length)
open Collision.Ring (Zone Stack factor factor_pos)

variable {S : Stack} {ν : State} {z : UnitFn} {Δ C M T η H ε B u : ℝ}

private theorem radii_pos (hB : 0 < B) (hu : 0 < u) : ∀ v ∈ ({B,u} : Finset ℝ), 0 < v := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hB
  exact (Finset.mem_singleton.mp hv).symm ▸ hu

private theorem avg_estimate {n d : ℕ} {P N : List Site} {U V : Legs} {E L : ℝ}
    (hs : Centered S H ε) (ht : Target n H B d P N) (hf : Clear n ε u U V)
    (hU : U.length ≤ 3) (hV : V.length ≤ 3) (F : Legs → Legs → ℝ)
    (hp : ∀ q, q ≤ d + d → E * 32 ^ q ≤ L)
    (h : ∀ {X Y : Legs}, Ring.Front n S.radius S.zone (level n H B u) X Y →
      X.length ≤ d → Y.length ≤ d → |F X Y| ≤ E * Ring.mass Δ (level n H B u) X Y) :
    |avg P N (fun X Y => F (U ++ X) (V ++ Y)) / normal Δ B N.length| ≤
      L * factor Δ u ^ V.length := by
  have hn := normal_pos Δ (ht.pos.trans_le ht.large) N.length
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  have hx : U.length + P.length ≤ d := by have := ht.lengthP; omega
  have hy : V.length + N.length ≤ d := by have := ht.lengthN; omega
  refine abs_avg_le_of_forall fun σ τ => ?_
  have ho := ht.outer σ τ
  have he := h (ho.front hs hf) (by rwa [List.length_append, assign_length])
    (by rwa [List.length_append, assign_length])
  rw [ho.mass Δ hs hf, assign_length, assign_length, ← mul_assoc E, ← mul_assoc E] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hp _ (Nat.add_le_add hx hy)) (pow_nonneg (factor_pos Δ hf.pos).le _)) hn.le)

theorem Ready.bound (h : Ready ν z Δ C M T η H ε S) (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Site} {U V : Legs},
      Target n H B d P N → Clear n ε u U V → U.length ≤ 3 → V.length ≤ 3 →
      |folded S ν z n Δ B P N U V| ≤ price d T * factor Δ u ^ V.length := by
  filter_upwards [Ring.Plan.read_le h.valid h.regular h.grid h.capacity
    (radii_pos (h.pos.trans_le hB) hu)] with n hn P N U V ht hf hU hV
  exact avg_estimate h.centered ht hf hU hV (S.read ν z n)
    (fun _ hq => ceiling_le h.nonneg hq) (fun hfr hp hq =>
      hn (level_range n H B u) hfr hp hq Finset.univ)

theorem Ready.step {r t : ℝ} {D : Zone} (h : Ready ν z Δ C M T η H ε (S.push r D t))
    (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Site} {U V : Legs},
      Target n H B d P N → Clear n ε u U V → U.length ≤ 3 → V.length ≤ 3 →
      |folded (S.push r D t) ν z n Δ B P N U V -
        (folded S ν z n Δ B P N U V + t * D.sum n (marked S ν z n Δ B P N U V))| ≤
        price d T * (M * |t|) ^ 2 * factor Δ u ^ V.length := by
  filter_upwards [h.valid.step h.regular h.grid h.capacity
    (radii_pos (h.pos.trans_le hB) hu)] with n hn P N U V ht hf hU hV
  rw [← avg_remainder]
  refine avg_estimate (E := Layer.penalty d T * (M * |t|) ^ 2) h.centered ht hf hU hV
    (fun X Y => (S.push r D t).read ν z n X Y -
      (S.read ν z n X Y + t * D.sum n (S.mark ν z n X Y))) ?_
    (fun hfr hp hq => hn (level_range n H B u) hfr hp hq)
  intro q hq
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (penalty_le h.nonneg hq) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
