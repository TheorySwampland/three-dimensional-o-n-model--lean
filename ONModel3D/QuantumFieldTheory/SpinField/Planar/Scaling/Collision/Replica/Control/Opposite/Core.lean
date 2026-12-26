module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Insert
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Basic

/-! Charge the cost of a short pair entirely to the positive leg.
The two possible negative charges come from distinct fields. Original
positive endpoints therefore keep their initial weight. Unseparated
original endpoints are on different sheets, where a vertical crossing
gives the ordinary product bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control

open NonGaussian.Bridge
open Collision.Group (total)
open Weight (prod prod_add prod_single prod_congr prod_nonneg)

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {g : Graph I E} {v w : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w}
    {R : Units I} {L u : ℝ} {p n s t : I → ℕ} {d : ℕ} {i j : I}

omit [DecidableEq I] in
private theorem prod_one {A : I → ℝ} {e : I → ℕ} (h : ∀ x, e x ≠ 0 → A x = 1) :
    prod A e = 1 :=
  (prod_congr (β := fun _ => 1) e h).trans (by simp [Weight.prod])

omit [DecidableEq I] in
private theorem one_le_cost (R : Units I) (x : I) (e : I → ℕ) :
    1 ≤ prod (R.H x) e :=
  Finset.one_le_prod₀ fun y _ => one_le_pow₀ (R.one x y)

/-- The double graph and the three-sheet graph have the same weights
when the marked pair carries opposite signs. -/
theorem opposite_of_weighted (h : Control g v w hv hw R L u)
    (hf : R.Fits v w d p n s t) (hi : w i ≠ 0) (hj : w j ≠ 0)
    (F : Truncate.Table I)
    (hF : ∀ (p' n' s' t' : I → ℕ) (α : I → ℝ), 0 ≤ α →
      (∀ x y, p' x ≠ 0 ∨ t' x ≠ 0 ∨ x = i → n' y ≠ 0 ∨ s' y ≠ 0 ∨ y = j →
        R.a x * R.b y * R.H x y ≤ α x * R.b y ∨
          (R.a x * R.b y ≤ α x * R.b y ∧ R.Clean v w x y ∧
            ¬ ((p' x ≠ 0 ∧ n' y ≠ 0) ∨ ((t' x ≠ 0 ∨ x = i) ∧ (s' y ≠ 0 ∨ y = j))))) →
      F p' n' s' t' ≤ mass g (v+w) * ((total p' + total t' + 1).factorial : ℝ) *
        (prod α p' * prod R.b n' * prod R.b s' * prod α t' * R.b j * α i)) :
    R.Opposite v p n s t F (budget g v w d * R.a i * R.b j * R.H i j) := by
  let A (e : I → ℕ) (x : I) := R.a x * R.H x j * prod (R.H x) e
  have aux (p' n' e f : I → ℕ) (hp : p' ≤ p) (hn : n' ≤ n)
      (he : ∀ y, e y ≠ 0 → v y ≠ 0) (ht : ∀ x, f x ≠ 0 → v x ≠ 0)
      (hc : total f ≤ 1) :
      F p' n' (s+e) (t+f) ≤ budget g v w d * R.a i * R.b j * R.H i j *
        R.value p' n' s t * prod R.b e * prod (A e) f := by
    have ha : 0 ≤ A e := fun x => mul_nonneg (mul_nonneg (R.ha x) (R.nonneg _ _))
      (zero_le_one.trans (one_le_cost _ _ _))
    have plain (x : I) (hx : p x ≠ 0 ∨ t x ≠ 0) : A e x = R.a x := by
      have h₁ := hf.source x j hx (.inr hj)
      have h₂ : prod (R.H x) e = 1 := prod_one fun y hy => hf.source x y hx (.inl (he y hy))
      unfold A
      rw [h₁,h₂,mul_one,mul_one]
    have hwgt (x y : I) (hx : p' x ≠ 0 ∨ (t+f) x ≠ 0 ∨ x = i)
        (hy : n' y ≠ 0 ∨ (s+e) y ≠ 0 ∨ y = j) :
        R.a x * R.b y * R.H x y ≤ A e x * R.b y ∨
          (R.a x * R.b y ≤ A e x * R.b y ∧ R.Clean v w x y ∧
            ¬ ((p' x ≠ 0 ∧ n' y ≠ 0) ∨ (((t+f) x ≠ 0 ∨ x = i) ∧ ((s+e) y ≠ 0 ∨ y = j)))) := by
      have h₁ := one_le_cost R x e
      have h₂ := R.one x j
      have upper (hh : R.H x y ≤ R.H x j * prod (R.H x) e) :
          R.a x * R.b y * R.H x y ≤ A e x * R.b y := by
        refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (R.ha x) (R.hb y))).trans_eq ?_
        unfold A
        ac_rfl
      by_cases hyj : y = j
      · subst y
        exact .inl (upper (le_mul_of_one_le_right (R.nonneg _ _) h₁))
      by_cases hey : e y ≠ 0
      · refine .inl (upper (le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans h₁) h₂)))
        rw [← Weight.prod_remove (R.H x) hey]
        exact le_mul_of_one_le_left (R.nonneg _ _) (one_le_cost _ _ _)
      by_cases hh : R.H x y = 1
      · exact .inl (upper (hh.le.trans (one_le_mul_of_one_le_of_one_le h₂ h₁)))
      have extY : n y ≠ 0 ∨ s y ≠ 0 := by
        rcases hy with hy | hy | hy
        · exact .inl (support hn hy)
        · exact .inr ((support_add hy).resolve_right hey)
        · exact (hyj hy).elim
      have inactive : ¬ (v x ≠ 0 ∨ w x ≠ 0) := fun ha => hh (hf.target x y ha extY)
      have hxi : x ≠ i := fun eq => inactive (.inr (eq.symm ▸ hi))
      have hfx : ¬ f x ≠ 0 := fun hz => inactive (.inl (ht x hz))
      have extX : p x ≠ 0 ∨ t x ≠ 0 := by
        rcases hx with hx | hx | hx
        · exact .inl (support hp hx)
        · exact .inr ((support_add hx).resolve_right hfx)
        · exact (hxi hx).elim
      refine .inr ⟨by rw [plain x extX], hf.clean extX extY, ?_⟩
      rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
      · exact hh (hf.plain x y (.inl ⟨support hp hx,support hn hy⟩))
      · exact hh (hf.plain x y (.inr ⟨(support_add (hx.resolve_right hxi)).resolve_right hfx,
          (support_add (hy.resolve_right hyj)).resolve_right hey⟩))
    have hi' : A e i = R.a i * R.H i j := by
      have hz : prod (R.H i) e = 1 := prod_one fun y hy => h.reverse _ _ hi (he y hy)
      exact (congrArg (_ * ·) hz).trans (mul_one _)
    have hk : total p' + total (t+f) + 1 ≤ d+2 := by
      rw [Group.total_add]
      have := hf.pos
      have := total_mono hp
      omega
    have hfac := mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ) |>.mpr (Nat.factorial_le hk)) (mass_pos g (v+w)).le
    refine (hF p' n' (s+e) (t+f) (A e) ha hwgt).trans
      ((mul_le_mul_of_nonneg_right hfac ?_).trans_eq ?_)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (prod_nonneg ha _) (prod_nonneg R.hb _)) (prod_nonneg R.hb _))
        (prod_nonneg ha _)) (R.hb _)) (ha _)
    · rw [prod_add _ s, prod_add _ t, prod_congr p' (fun x hx => plain x (.inl (support hp hx))),
        prod_congr t (fun x hx => plain x (.inr hx)), hi',Units.value,budget]
      ac_rfl
  have none (x : I) (hx : (0 : I → ℕ) x ≠ 0) : v x ≠ 0 := (hx rfl).elim
  have mark {k : I} (hk : v k ≠ 0) (x : I) (hx : (Pi.single k 1 : I → ℕ) x ≠ 0) : v x ≠ 0 := by
    have he : x = k := by_contra fun he => hx (Pi.single_eq_of_ne he _)
    exact he.symm ▸ hk
  refine ⟨?_,?_,?_,?_⟩
  · intro p' n' hp hn
    simpa only [add_zero,Weight.prod_zero,mul_one] using aux p' n' 0 0 hp hn none none (by simp)
  · intro p' n' m hp hn hm
    simpa only [add_zero,Weight.prod_zero,prod_single,mul_one] using
      aux p' n' (Pi.single m 1) 0 hp hn (mark hm) none (by simp)
  · intro p' n' k hp hn hk
    simpa only [add_zero,Weight.prod_zero,prod_single,A,h.apart k j hk hj,mul_one] using
      aux p' n' 0 (Pi.single k 1) hp hn none (mark hk) (by simp)
  · intro p' n' m k hp hn hm hk
    simpa only [prod_single,A,h.apart k j hk hj,mul_one,one_mul,mul_assoc] using
      aux p' n' (Pi.single m 1) (Pi.single k 1) hp hn (mark hm) (mark hk) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control
