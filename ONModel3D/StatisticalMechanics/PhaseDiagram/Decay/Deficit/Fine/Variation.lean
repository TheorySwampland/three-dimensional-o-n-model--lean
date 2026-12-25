module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Offset

/-! From the one-step variation of a smoothing weight to the variation under any
even shift within a cell, slow/fine.md (6). The bounds hold on arbitrary finite sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {ω : Site → ℝ} {v w : Site} {a b : ℝ} {K s d : ℕ}

def Variation (ω : Site → ℝ) (v : Site) (a : ℝ) : Prop :=
  ∀ X : Finset Site, ∑ z ∈ X, |ω (z + v) - ω z| ≤ a

theorem Variation.translate (h : Variation ω v a) (w : Site) (X : Finset Site) :
    ∑ z ∈ X, |ω (z + w + v) - ω (z + w)| ≤ a := by
  have hi : Set.InjOn (· + w) (↑X : Set Site) := fun _ _ _ _ he => add_right_cancel he
  simpa only [sum_image hi] using h (X.image (· + w))

theorem Variation.neg (h : Variation ω v a) : Variation ω (-v) a := by
  intro X
  refine (sum_congr rfl fun z _ => ?_).trans_le (h.translate (-v) X)
  rw [add_assoc, neg_add_cancel, add_zero, abs_sub_comm]

theorem Variation.add (h : Variation ω v a) (g : Variation ω w b) :
    Variation ω (v+w) (a+b) := by
  intro X
  refine (sum_le_sum fun z _ => abs_sub_le _ (ω (z + v)) _).trans ?_
  rw [sum_add_distrib, add_comm a b]
  simpa only [add_assoc] using add_le_add (g.translate v X) (h X)

theorem Variation.sum {ι : Type} {z : ι → Site} {f : ι → ℝ} (S : Finset ι)
    (h : ∀ i ∈ S, Variation ω (z i) (f i)) : Variation ω (∑ i ∈ S, z i) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro X; simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Variation.mono (h : Variation ω v a) (hab : a ≤ b) : Variation ω v b :=
  fun X => (h X).trans hab

theorem axis_variation (h : Table.Smooth.IsSmoothing K s ω) (c : Fin 3) (n : ℤ) :
    Variation ω (Pi.single c (n+n)) (|n| * (32 * (K:ℝ)^5 / s)) := by
  have hstep : Variation ω (Pi.single c 2) (32 * (K:ℝ)^5 / s) := h.step c
  induction n using Int.induction_on with
  | zero => intro X; simp
  | succ n ih =>
    rw [show (n:ℤ) + 1 + (n + 1) = n + n + 2 by omega, Pi.single_add]
    refine (ih.add hstep).mono ?_
    rw [abs_of_nonneg (by omega : (0:ℤ) ≤ n + 1), abs_of_nonneg (by omega : (0:ℤ) ≤ n)]
    push_cast
    exact le_of_eq (by ring)
  | pred n ih =>
    rw [show -(n:ℤ) - 1 + (-n - 1) = -n + -n + -2 by omega, Pi.single_add, Pi.single_neg c 2]
    refine (ih.add hstep.neg).mono ?_
    rw [abs_of_nonpos (by omega : -(n:ℤ) - 1 ≤ 0), abs_neg, abs_of_nonneg (by omega : (0:ℤ) ≤ n)]
    push_cast
    exact le_of_eq (by ring)

/-- The cost in one norm of an even shift of size at most `d`. -/
theorem variation (h : Table.Smooth.IsSmoothing K s ω) (hv : ∀ c, Even (v c) ∧ |v c| ≤ (d:ℤ)) :
    Variation ω v (96 * (K:ℝ)^5 * d / s) := by
  have ht (c : Fin 3) : Variation ω (Pi.single c (v c)) ((d:ℝ) * (32 * (K:ℝ)^5 / s)) := by
    obtain ⟨⟨n,hn⟩,hb⟩ := hv c
    rw [hn] at hb ⊢
    refine (axis_variation h c n).mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : |n| ≤ (d:ℤ) := by rw [abs_le] at hb ⊢; omega
    exact_mod_cast this
  have e : ∑ c, (Pi.single c (v c) : Site) = v := by
    funext j
    rw [Finset.sum_apply, sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have ht' := Variation.sum univ (fun c _ => ht c)
  rw [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht'
  exact ht'.mono (by push_cast; exact le_of_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
