module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Read

/-! Summing a selected column over the covering tests. The selection can overlap when
two mirrors cover the same row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open Finset Endpoint
open scoped Classical

variable {ι X : Type} [Fintype X] {β : ℝ}

theorem sum_cover (D : Finset ι) (M : X → Prop) [DecidablePred M] (G : ι → X → Prop)
    (f g : X → ℝ) (hg : ∀ x, 0 ≤ g x) (hfg : ∀ x, f x ≤ g x)
    (hc : ∀ x, M x → ∃ b ∈ D, G b x)
    (h : ∀ b ∈ D, (∑ x : {x // G b x}, g x.val) ≤ β) :
    (∑ x, if M x then f x else 0) ≤ D.card * β := by
  let z (b : ι) (x : X) := if G b x then g x else 0
  have hz (b x) : 0 ≤ z b x := by unfold z; split_ifs; exacts [hg x,le_rfl]
  have h₁ (b) (hb : b ∈ D) : (∑ x, z b x) ≤ β := by
    unfold z
    rw [← sum_filter,sum_subtype _ (show ∀ x : X, x ∈ ({x | G b x} : Finset X) ↔ G b x by simp)]
    exact h b hb
  have h₂ := sum_le_sum h₁
  rw [sum_const,nsmul_eq_mul,sum_comm] at h₂
  refine le_trans (sum_le_sum fun x _ => ?_) h₂
  split_ifs with hx
  · obtain ⟨b,hb,hbx⟩ := hc x hx
    exact (hfg x).trans ((le_of_eq (ite_eq_left hbx).symm).trans
      (single_le_sum (f := fun b => z b x) (fun b _ => hz b x) hb))
  · exact sum_nonneg fun b _ => hz b x

variable {r L R : ℕ} {A v u : ℝ} {S : Finset Site}

theorem height_sq (x : Fin r → ↥S) :
    Report.groupHeight A L R v x ^ 2 = square A L R (fun x : ↥S => (x.val 0).toNat) v x := by
  rw [Report.groupHeight,div_pow,mul_pow,Real.sq_sqrt (show 0 ≤ shape A L R x from
    Shape.weight_pos.le),Real.sq_sqrt (Nat.cast_nonneg _),square]
  rw [← pow_mul,mul_comm r]
  rfl

theorem height_le (x : Fin r → ↥S) (hv : 0 < v) (hu : v ≤ u) (f : ℝ) :
    square A L R (fun x : ↥S => (x.val 0).toNat) u x * f ^ 2 ≤
      (Report.groupHeight A L R v x * f) ^ 2 := by
  rw [mul_pow,height_sq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact div_le_div_of_nonneg_left Shape.weight_pos.le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hu _) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
