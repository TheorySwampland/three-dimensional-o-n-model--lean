module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Lift.Operation

/-! A cut of a positive leg can use an external endpoint or mark a
vertical arrow. The second choice leaves one extra endpoint on the
opposite sheet. Exchanging both orientations gives the negative cut. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge Sector
open Collision.Group (mix_add mix_const_mul)

variable {I E : Type} [DecidableEq I] {v : I → ℝ} {F : Table I}

private noncomputable def leg (i : I) (F : Table I) : Table I :=
  fun p n s t => (p i : ℝ) * F (p - Pi.single i 1) n s t

private theorem split_leg (i : I) (F : Table I) (p n s t : I → ℕ) :
    (fun a b => leg i F (p + a) (n + b) (s + a) (t + b)) =
      fun a b => (p i : ℝ) * F (p - Pi.single i 1 + a) (n + b) (s + a) (t + b) +
        (a i : ℝ) * F (p + (a - Pi.single i 1)) (n + b)
          (s + Pi.single i 1 + (a - Pi.single i 1)) (t + b) := by
  have he (a b : I → ℕ) (ha : a i ≠ 0) :
      a + b - Pi.single i 1 = a - Pi.single i 1 + b := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp [hj]
  funext a b
  rw [leg, Pi.add_apply, Nat.cast_add, add_mul]
  congr 1
  · by_cases hp : p i = 0
    · simp [hp]
    rw [he p a hp]
  · by_cases ha : a i = 0
    · simp [ha]
    rw [add_comm p a, he a p ha, add_comm (a - Pi.single i 1) p, add_assoc s,
      add_comm (Pi.single i 1), restore_single ha]

variable [Fintype I]

private theorem converges_leg (hF : Converges v F) (i : I) :
    Converges v (leg i F) := by
  intro p n s t
  rw [split_leg]
  exact ((hF (p - Pi.single i 1) n s t).const_mul (p i : ℝ)).add
    ((hF p n (s + Pi.single i 1) t).mark_left i)

private theorem lift_leg (hF : Converges v F) (i : I) :
    lift v (leg i F) = fun p n s t =>
      (p i : ℝ) * lift v F (p - Pi.single i 1) n s t +
      v i * lift v F p n (s + Pi.single i 1) t := by
  funext p n s t
  have h₀ := hF (p - Pi.single i 1) n s t
  have h₁ := hF p n (s + Pi.single i 1) t
  unfold lift
  rw [split_leg, mix_add (h₀.const_mul (p i : ℝ)) (h₁.mark_left i), mix_const_mul,
    h₁.mix_mark_left i]

variable [Fintype E]

theorem Converges.cutP (hF : Converges v F) (g : Graph I E) (i : I) :
    Converges v (Truncate.cutP g 0 i F) := by
  unfold Truncate.cutP
  simp only [Pi.zero_apply, zero_mul, add_zero]
  exact Converges.finsetSum Finset.univ
    (fun h p n s t => response g 1 h i * leg h F p n s t)
    fun h _ => (converges_leg hF h).const_mul _

theorem Converges.lift_cutP (hF : Converges v F) (g : Graph I E) (i : I) :
    lift v (Truncate.cutP g 0 i F) = Truncate.cutP g v i (lift v F) := by
  let H (h : I) : Table I := fun p n s t => response g 1 h i * leg h F p n s t
  have hc (h : I) : Converges v (H h) := (converges_leg hF h).const_mul _
  have he : Truncate.cutP g 0 i F = fun p n s t => ∑ h, H h p n s t := by
    unfold Truncate.cutP
    simp only [Pi.zero_apply, zero_mul, add_zero, H, leg]
  rw [he, lift_finsetSum Finset.univ H (fun h _ => hc h)]
  funext p n s t
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold H
  rw [(converges_leg hF h).lift_const_mul, lift_leg hF]

theorem Converges.cutN (hF : Converges v F) (g : Graph I E) (i : I) :
    Converges v (Truncate.cutN g 0 i F) :=
  (hF.swap.cutP g i).swap

theorem Converges.lift_cutN (hF : Converges v F) (g : Graph I E) (i : I) :
    lift v (Truncate.cutN g 0 i F) = Truncate.cutN g v i (lift v F) := by
  change lift v (fun p n s t => Truncate.cutP g 0 i (fun a b c d => F b a d c) n p t s) = _
  rw [lift_swap, hF.swap.lift_cutP g i, lift_swap]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
