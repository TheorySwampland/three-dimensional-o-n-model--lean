module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Lower
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Signed

/-! The first moment at one new site is at most proportional to its length and
to the first moment of the force at length zero,
uniform-phase-diagram/arm/radial.md, lines 114–120. The average over the sign of
the new spin leaves a hyperbolic sine of the force. Its addition formula
separates readings odd in exactly one neighbouring sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection
open Sign (flip unit unit_eq flip_hidden flip_other flip_one integral_flip)

theorem abs_sinh_le (x : ℝ) : |Real.sinh x| ≤ |x| * Real.exp |x| := by
  rw [Real.abs_sinh, Real.sinh_eq]
  have h := Real.add_one_le_exp (-(2 * |x|))
  have h1 : Real.exp (-|x|) = Real.exp |x| * Real.exp (-(2 * |x|)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h1]
  nlinarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos |x|).le]

theorem cosh_le_exp (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_le_exp.mpr (neg_le_self (abs_nonneg x))
  linarith only [this]

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
  {N : ℕ+} {a b : Fin N} {d : ℕ} {k K : ℝ}

namespace Frame

variable {M : Frame I E P}

/-- The part of the coupling at a new site without the coordinate along the field. -/
def side (M : Frame I E P) (a : Fin N) (p : P) (σ : I ⊕ P → Spin N) : ℝ :=
  M.strength p * (∑ k ∈ Finset.univ.erase a, (σ (Sum.inr p)).val k * (σ (Sum.inl (M.left p))).val k +
    ∑ k ∈ Finset.univ.erase a, (σ (Sum.inr p)).val k * (σ (Sum.inl (M.right p))).val k)

omit [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P] in
theorem abs_erase_le (σ : I ⊕ P → Spin N) (i j : I ⊕ P) :
    |∑ k ∈ Finset.univ.erase a, (σ i).val k * (σ j).val k| ≤ 1 := by
  have hs (l : I ⊕ P) : ∑ k ∈ Finset.univ.erase a, (σ l).val k ^ 2 ≤ 1 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
      sq_nonneg _).trans (sum_sq σ l).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ k ∈ Finset.univ.erase a, |(σ i).val k * (σ j).val k| ≤
      ∑ k ∈ Finset.univ.erase a, ((σ i).val k ^ 2 + (σ j).val k ^ 2) / 2 :=
    Finset.sum_le_sum fun k _ => by
      rw [abs_mul, ← sq_abs ((σ i).val k), ← sq_abs ((σ j).val k)]
      nlinarith only [sq_nonneg (|(σ i).val k| - |(σ j).val k|)]
  refine h1.trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith only [hs i, hs j]

omit [Fintype E] [DecidableEq I] [DecidableEq P] [Fintype I] [Fintype P] in
theorem ev_lean (a : Fin N) (p : P) (σ : I ⊕ P → Spin N) : ev (M.lean a p) σ =
    M.side a p σ + (σ (Sum.inr p)).val a * (M.strength p * ((σ (Sum.inl (M.left p))).val a +
      (σ (Sum.inl (M.right p))).val a) + M.pull) := by
  simp only [lean_eq, ev_add, ev_mul, ev_C, ev_sum, ev_X, side]
  rw [← Finset.add_sum_erase _ (fun k => (σ (Sum.inr p)).val k * (σ (Sum.inl (M.left p))).val k)
    (Finset.mem_univ a), ← Finset.add_sum_erase _
      (fun k => (σ (Sum.inr p)).val k * (σ (Sum.inl (M.right p))).val k) (Finset.mem_univ a)]
  ring

omit [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P] in
theorem side_flip (a : Fin N) (p : P) (ε : I ⊕ P → ℤˣ) (σ : I ⊕ P → Spin N) :
    M.side a p (flip a ε σ) = M.side a p σ := by
  have h (i j : I ⊕ P) : ∑ k ∈ Finset.univ.erase a, (flip a ε σ i).val k * (flip a ε σ j).val k =
      ∑ k ∈ Finset.univ.erase a, (σ i).val k * (σ j).val k :=
    Finset.sum_congr rfl fun k hk => by
      rw [flip_other _ _ _ (Finset.ne_of_mem_erase hk), flip_other _ _ _ (Finset.ne_of_mem_erase hk)]
  rw [side, side, h, h]

/-- At length zero the action does not see the new spin. -/
theorem action_flip (a : Fin N) (p : P) (t : P → ℝ) (σ : I ⊕ P → Spin N) :
    ev (M.action a (Function.update t p 0)) (flip a (Pi.mulSingle (Sum.inr p) (-1)) σ) =
      ev (M.action a (Function.update t p 0)) σ := by
  let ε : I ⊕ P → ℤˣ := Pi.mulSingle (Sum.inr p) (-1)
  have h1 (i : I) : ε (Sum.inl i) = 1 := Pi.mulSingle_eq_of_ne Sum.inl_ne_inr _
  have h2 (q : P) (hq : q ≠ p) : ε (Sum.inr q) = 1 :=
    Pi.mulSingle_eq_of_ne (fun h => hq (Sum.inr_injective h)) _
  conv_rhs => rw [← flip_one (a := a) σ]
  rw [action, ev_flip, ev_flip]
  refine congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun e _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_))
  · rcases e with e | q | q
    · simp only [tail, head, Sum.elim_inl, Function.comp_apply]
      change _ * (unit (ε _) * unit (ε _)) = _
      rw [h1, h1]
      rfl
    all_goals
      by_cases hq : q = p
      · subst hq
        simp [bond]
      · simp only [tail, head, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
        change _ * (unit (ε _) * unit (ε _)) = _
        rw [h1, h2 q hq]
        rfl
  · rcases i with i | q
    · change _ * unit (ε _) = _
      rw [h1]
      rfl
    · by_cases hq : q = p
      · subst hq
        simp [tilt]
      · change _ * unit (ε _) = _
        rw [h2 q hq]
        rfl

/-- The first moment after the average over the sign of the new spin. -/
theorem moment_axis_eq (a : Fin N) (p : P) (t : P → ℝ) (r : ℝ) :
    M.moment a (X (Sum.inr p, a)) (Function.update t p r) =
      ∫ σ, (σ (Sum.inr p)).val a * Real.exp (r * M.side a p σ) *
        Real.sinh (r * ((σ (Sum.inr p)).val a * (M.strength p * ((σ (Sum.inl (M.left p))).val a +
          (σ (Sum.inl (M.right p))).val a) + M.pull))) *
            Real.exp (ev (M.action a (Function.update t p 0)) σ) ∂prior (I ⊕ P) N := by
  let S := M.action a (Function.update t p 0)
  let F (σ : I ⊕ P → Spin N) := (σ (Sum.inr p)).val a * Real.exp (ev (S + C r * M.lean a p) σ)
  let ε : I ⊕ P → ℤˣ := Pi.mulSingle (Sum.inr p) (-1)
  have hF : Continuous F := ((continuous_ev (X (Sum.inr p, a))).congr fun σ => ev_X _ _).mul
    (continuous_ev _).rexp
  have h1 : M.moment a (X (Sum.inr p, a)) (Function.update t p r) = ∫ σ, F σ ∂prior (I ⊕ P) N := by
    rw [moment_apply, action_update, total]
    simp only [ev_X]
    rfl
  have h2 := integral_flip (a := a) ε F
  have h3 : ∫ σ, F σ ∂prior (I ⊕ P) N = ∫ σ, (F σ + F (flip a ε σ)) / 2 ∂prior (I ⊕ P) N := by
    have h4 : ∫ σ, F σ + F (flip a ε σ) ∂prior (I ⊕ P) N =
        ∫ σ, F σ ∂prior (I ⊕ P) N + ∫ σ, F (flip a ε σ) ∂prior (I ⊕ P) N :=
      integral_add (Sign.integrable_of_continuous hF)
        (Sign.integrable_of_continuous (hF.comp (Sign.continuous_flip ε)))
    rw [integral_div, h4, h2]
    ring
  rw [h1, h3]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have hp : unit (ε (Sum.inr p)) = -1 := by simp [ε, unit]
  have hi (i : I) : unit (ε (Sum.inl i)) = 1 := by
    rw [show ε (Sum.inl i) = 1 from Pi.mulSingle_eq_of_ne Sum.inl_ne_inr _, Sign.unit_one]
  have hS : ev S (flip a ε σ) = ev S σ := M.action_flip a p t σ
  simp only [F, ev_add, ev_mul, ev_C, hS, ev_lean, side_flip, flip_hidden, hp, hi]
  rw [Real.sinh_eq]
  let x := (σ (Sum.inr p)).val a
  let y := M.strength p * ((σ (Sum.inl (M.left p))).val a + (σ (Sum.inl (M.right p))).val a) + M.pull
  have e1 : Real.exp (ev S σ + r * (M.side a p σ + x * y)) =
      Real.exp (r * M.side a p σ) * Real.exp (r * (x * y)) * Real.exp (ev S σ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have e2 : Real.exp (ev S σ + r * (M.side a p σ + -1 * x * y)) =
      Real.exp (r * M.side a p σ) * Real.exp (-(r * (x * y))) * Real.exp (ev S σ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp only [one_mul]
  change (x * Real.exp (ev S σ + r * (M.side a p σ + x * y)) +
    -1 * x * Real.exp (ev S σ + r * (M.side a p σ + -1 * x * y))) / 2 =
      x * Real.exp (r * M.side a p σ) *
        ((Real.exp (r * (x * y)) - Real.exp (-(r * (x * y)))) / 2) * Real.exp (ev S σ)
  rw [e1, e2]
  ring

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
