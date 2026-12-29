module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Overlap.Project
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Changing the likelihood window costs a higher contrast moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Finset Reference
open Meet.Reading (record project)
open Meet.Taylor (table)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {W V : Finset Site}

theorem sharp_change_moment (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) (h : W ⊆ V) {J k : ℕ} (hJ : 0 < J) (hk : 0 < k)
    (F : (↥W → A) → ℝ) {R : ℝ} (hR : 0 ≤ R) (hm : (record p q V).moment (2 * J) ≤ R ^ (2 * J)) :
    (table q hq V).mean
        (fun x => |sharp p q V (F ∘ project h) x - sharp p q W F (project h x)| ^ k) ≤
      (4 * 3 ^ J) * Real.sqrt ((table p hp W).mean (fun x => |F x| ^ (2 * k))) * R ^ J := by
  let Q := table q hq V
  let U := sharp p q V (F ∘ project h)
  let T := sharp p q W F ∘ project h
  let D (x : ↥V → A) := |U x - T x| ^ k
  let B (x : ↥V → A) := if good p q V x ↔ good p q W (project h x) then (0 : ℝ) else 1
  let M := (table p hp W).mean (fun x => |F x| ^ (2 * k))
  have hpoint (x) : D x * B x = D x ∧ D x ^ 2 ≤ |U x| ^ (2 * k) + |T x| ^ (2 * k) ∧
      B x ^ 2 ≤ discarded p q V x + discarded p q W (project h x) := by
    by_cases hV : good p q V x <;> by_cases hW : good p q W (project h x) <;>
      simp [D, B, U, T, sharp, discarded, hV, hW, hk.ne', ← pow_mul, Nat.mul_comm k 2]
  have hk' : 0 < 2 * k := Nat.mul_pos (by decide) hk
  have hD : Q.mean (fun x => D x ^ 2) ≤ 4 * M := by
    calc
      _ ≤ Q.mean (fun x => |U x| ^ (2 * k) + |T x| ^ (2 * k)) :=
        Q.mean_mono fun x => (hpoint x).2.1
      _ = Q.mean (fun x => |U x| ^ (2 * k)) + Q.mean (fun x => |T x| ^ (2 * k)) :=
        Q.mean_add _ _
      _ ≤ 2 * M + 2 * M := by
        apply add_le_add
        · refine (sharp_moment hp hq V hk' (F ∘ project h)).trans_eq ?_
          rw [show (table p hp V).mean (fun x => |(F ∘ project h) x| ^ (2 * k)) = M from
            mean_lift hp h (fun x => |F x| ^ (2 * k))]
        · change (table q hq V).mean (fun x => |sharp p q W F (project h x)| ^ (2 * k)) ≤ _
          rw [mean_lift hq h (fun x => |sharp p q W F x| ^ (2 * k))]
          exact sharp_moment hp hq W hk' F
      _ = _ := by ring
  have hmW := (contrast_moment_mono hp hq h (Nat.mul_pos (by decide : 0 < 2) hJ)).trans hm
  have hbV := (discarded_moment (p := p) hq V (2 * J)).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  have hbW := (discarded_moment (p := p) hq W (2 * J)).trans
    (mul_le_mul_of_nonneg_left hmW (by positivity))
  have hB : Q.mean (fun x => B x ^ 2) ≤ (2 * 3 ^ J * R ^ J) ^ 2 := by
    calc
      _ ≤ Q.mean (fun x => discarded p q V x + discarded p q W (project h x)) :=
        Q.mean_mono fun x => (hpoint x).2.2
      _ = Q.mean (discarded p q V) + (table q hq W).mean (discarded p q W) := by
        rw [Q.mean_add]
        exact congrArg (Q.mean (discarded p q V) + ·) (mean_lift hq h (discarded p q W))
      _ ≤ 2 * 3 ^ (2 * J) * R ^ (2 * J) + 2 * 3 ^ (2 * J) * R ^ (2 * J) := add_le_add hbV hbW
      _ = _ := by rw [Nat.mul_comm 2 J, pow_mul, pow_mul]; ring
  have hD' : Real.sqrt (Q.mean (fun x => D x ^ 2)) ≤ 2 * Real.sqrt M := by
    refine (Real.sqrt_le_sqrt hD).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hB' : Real.sqrt (Q.mean (fun x => B x ^ 2)) ≤ 2 * 3 ^ J * R ^ J :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hB⟩
  have hw := Meet.Clipping.weighted (record p q V) D B
  change (∑ x, entries q V x * |D x| * |B x|) ≤
    Real.sqrt (Q.mean (fun x => D x ^ 2)) * Real.sqrt (Q.mean (fun x => B x ^ 2)) at hw
  have hd₀ (x) : 0 ≤ D x := pow_nonneg (abs_nonneg _) _
  have hb₀ (x) : 0 ≤ B x := by unfold B; split <;> norm_num
  have hprod (x) : D x * B x = D x := (hpoint x).1
  simp only [abs_of_nonneg (hd₀ _), abs_of_nonneg (hb₀ _), mul_assoc, hprod] at hw
  change Q.mean D ≤ _
  refine hw.trans ((mul_le_mul hD' hB' (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
  ring

theorem sharp_change (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) {N a J : ℕ} (h : W ⊆ box N)
    (hJ : 0 < J) {d : ℝ} (hd : distance (2 * J) a p q ≤ d) {k : ℕ} (hk : 0 < k)
    (F : (↥W → A) → ℝ) :
    (table q hq (box N)).mean
        (fun x => |sharp p q (box N) (F ∘ project h) x - sharp p q W F (project h x)| ^ k) ≤
      (4 * 3 ^ J) * Real.sqrt ((table p hp W).mean (fun x => |F x| ^ (2 * k))) *
        ((1 + (N : ℝ)) ^ a * d) ^ J := by
  let R := (1 + (N : ℝ)) ^ a
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hz := distance_nonneg (2 * J) a p q
  refine sharp_change_moment hp hq h hJ hk F (mul_nonneg hR (hz.trans hd)) ?_
  exact (moment_le (Nat.mul_pos (by decide : 0 < 2) hJ) a p q N).trans
    (pow_le_pow_left₀ (mul_nonneg hR hz) (mul_le_mul_of_nonneg_left hd hR) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
