module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Level

/-! Averaging the squared potential increment on cyclic quotients of a torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Profile

open Finset PhaseDiagram.Threshold Window
variable {p a n : ℕ} {L : Side} {w ε : ℝ}

section Quotient

variable {X : Type} [AddCommGroup X] [Fintype X] [NeZero p]

theorem sum_quotient (ρ : X →+ ZMod p) (hs : Function.Surjective ρ) (F : ZMod p → ℝ) :
    (p:ℝ) * ∑ x, F (ρ x) = Fintype.card X * ∑ t, F t := by
  have h (t : ZMod p) : (∑ x, F (ρ x)) = ∑ x, F (ρ x + t) := by
    obtain ⟨y,rfl⟩ := hs t
    simpa only [Equiv.coe_addRight, map_add] using
      (Equiv.sum_comp (Equiv.addRight y) fun x => F (ρ x)).symm
  calc
    _ = ∑ t : ZMod p, ∑ x, F (ρ x + t) := by
      simp only [← h, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      have k (x : X) : (∑ t, F (ρ x + t)) = ∑ t, F t := Equiv.sum_comp (Equiv.addLeft (ρ x)) F
      simp only [k, sum_const, card_univ, nsmul_eq_mul]

theorem quotient_lower (ρ : X →+ ZMod p) (hs : Function.Surjective ρ) (F : ZMod p → ℝ)
    {c B : ℝ} (h : (p:ℝ) * B ≤ c * ∑ t, F t) :
    Fintype.card X * B ≤ c * ∑ x, F (ρ x) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < p by exact_mod_cast NeZero.pos p)
  rw [mul_left_comm _ c, sum_quotient ρ hs, mul_left_comm, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Quotient

def projection (L : Side) (hd : p ∣ L.val) : Cube L →+ ZMod p where
  toFun x := ZMod.castHom hd (ZMod p) (x 0)
  map_zero' := by simp
  map_add' x y := map_add _ _ _

theorem projection_onto (L : Side) (hd : p ∣ L.val) :
    Function.Surjective (projection L hd) := by
  intro x
  obtain ⟨y,hy⟩ := ZMod.castHom_surjective hd x
  exact ⟨fun _ => y, hy⟩

def increment (b φ : ZMod p → ℝ) (d t : ZMod p) :=
  b t * b (t+d) * (φ t - φ (t+d))^2

theorem increment_nonneg {b : ZMod p → ℝ} (hb : 0 ≤ b) (φ : ZMod p → ℝ) (d t : ZMod p) :
    0 ≤ increment b φ d t :=
  mul_nonneg (mul_nonneg (hb _) (hb _)) (sq_nonneg _)

theorem sum_increment_neg [NeZero p] (b φ : ZMod p → ℝ) (d : ZMod p) :
    (∑ t, increment b φ (-d) t) = ∑ t, increment b φ d t := by
  rw [← Equiv.sum_comp (Equiv.addRight d) (increment b φ (-d))]
  refine sum_congr rfl fun t _ => ?_
  change increment b φ (-d) (t+d) = _
  simp only [increment, add_neg_cancel_right, mul_comm (b (t+d)), sub_sq_comm (φ (t+d))]

theorem sum_increment_level [NeZero p] (b φ : ZMod p → ℝ) (d : ZMod p) :
    (∑ t, increment b φ (level d) t) = ∑ t, increment b φ d t := by
  have he : (level d : ZMod p) = d ∨ (level d : ZMod p) = -d := by
    change (d.valMinAbs.natAbs : ZMod p) = d ∨ (d.valMinAbs.natAbs : ZMod p) = -d
    rw [ZMod.natCast_natAbs_valMinAbs]
    split <;> simp
  rcases he with e|e
  · rw [e]
  rw [e, sum_increment_neg]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Profile
end
