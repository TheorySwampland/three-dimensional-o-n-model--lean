module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Mode
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Solve the two-way linear equation on any finite set from the
steady mode identities. Correct the center without changing any
source. Bound the result in arbitrary small exponential weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent

open Green Real Filter Finset

section
variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L R : H →L[ℝ] G} {P : H →L[ℝ] X} {ρ K : ℝ} {M : Mode L R P ρ K}

/-- The right-hand counterparts of the one-step mode identities.
No inverse of either temporal coefficient is used. -/
structure Right (M : Mode L R P ρ K) : Prop where
  anchor : ∀ x, P (M.anchor x) = x
  fixed : ∀ x, R (M.anchor x) = L (M.anchor x)
  forward : ∀ k y, R (M.stable (k+1) y) = L (M.stable k y)
  backward : ∀ k y, L (M.unstable (k+1) y) = R (M.unstable k y)
  jump : ∀ y, R (M.stable 0 y) + L (M.unstable 0 y) + R (M.neutral y) = y

namespace Right

variable (h : Right M)

include h in
theorem neutral (y : G) : R (M.neutral y) = L (M.neutral y) := by
  have he := congrArg M.neutral (h.jump y)
  rw [map_add, map_add, M.right, M.left, M.right] at he
  rw [← he, map_add, map_add, map_add, map_add, h.fixed, h.fixed, h.fixed]

include h in
theorem past (i j : ℤ) (y : G) :
    R (M.past (i+1) j y) - L (M.past i j y) =
      if i = j then R (M.stable 0 y) else 0 := by
  rcases lt_trichotomy j i with ht | ht | ht
  · rw [Mode.past, Mode.past, ite_eq_left (by omega : j < i+1), ite_eq_left ht,
      ite_eq_right ht.ne', show (i+1-j-1).toNat = (i-j-1).toNat+1 by omega,
      h.forward,sub_self]
  · subst j
    simp only [Mode.past, ite_eq_left (by omega : i < i+1), lt_self_iff_false, ite_false,
      _root_.zero_apply, map_zero, sub_zero, ite_true, show (i+1-i-1).toNat = 0 by omega]
  · simp only [Mode.past, ite_eq_right (by omega : ¬ j < i+1), ite_eq_right (not_lt.mpr ht.le),
      _root_.zero_apply, map_zero, sub_self, ite_eq_right ht.ne]

include h in
theorem future (i j : ℤ) (y : G) :
    R (M.future (i+1) j y) - L (M.future i j y) =
      if i = j then L (M.unstable 0 y) else 0 := by
  rcases lt_trichotomy j i with ht | ht | ht
  · simp only [Mode.future, ite_eq_right (by omega : ¬ i+1 ≤ j), ite_eq_right (not_le.mpr ht),
      _root_.zero_apply, map_zero, sub_self, ite_eq_right ht.ne']
  · subst j
    simp only [Mode.future, ite_eq_right (by omega : ¬ i+1 ≤ i), le_refl, ite_true,
      _root_.zero_apply, map_zero, zero_sub, _root_.neg_apply, map_neg, neg_neg,
      sub_self, Int.toNat_zero]
  · rw [Mode.future,Mode.future,ite_eq_left (by omega : i+1 ≤ j),ite_eq_left ht.le,
      ite_eq_right ht.ne,_root_.neg_apply,_root_.neg_apply,map_neg,map_neg,
      show (j-i).toNat = (j-(i+1)).toNat+1 by omega, h.backward, sub_self]

include h in
theorem pinned (i j : ℤ) (y : G) :
    R (M.pinned (i+1) j y) - L (M.pinned i j y) =
      if i = j then R (M.neutral y) else 0 := by
  unfold Mode.pinned
  split_ifs <;> first | omega | simp only [_root_.zero_apply, _root_.neg_apply,
    map_neg, map_zero, h.neutral, sub_self, sub_zero, zero_sub, neg_neg]

include h in
theorem impulse (i j : ℤ) (y : G) :
    R (M.row (i+1) j y) - L (M.row i j y) = if i = j then y else 0 := by
  simp only [Mode.row, _root_.add_apply, map_add]
  rw [add_sub_add_comm, add_sub_add_comm, h.past, h.future, h.pinned]
  split
  · exact h.jump y
  · simp

end Right

/-- Finite data are the center value and the source on a specified
finite set of layers. -/
abbrev Data (X G : Type*) (S : Finset ℤ) := X × (↥S → G)

variable (M : Mode L R P ρ K) (S : Finset ℤ)

def part (i : ℤ) : Data X G S →L[ℝ] H :=
  ∑ j : ↥S, (M.row i j.val).comp
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ X (↥S → G)))

theorem part_apply (i : ℤ) (f : Data X G S) :
    part M S i f = ∑ j : ↥S, M.row i j.val (f.2 j) := by
  rw [part, sum_apply]
  rfl

/-- Correct the source solution by a neutral vector to impose the
pin. The stable and unstable pieces need not vanish at the detector. -/
def solve (i : ℤ) : Data X G S →L[ℝ] H :=
  part M S i + M.anchor.comp (ContinuousLinearMap.fst ℝ X (↥S → G) - P.comp (part M S 0))

theorem solve_apply (i : ℤ) (f : Data X G S) :
    solve M S i f = part M S i f + M.anchor (f.1 - P (part M S 0 f)) := rfl

variable {M S}

theorem Right.pin (h : Right M) (f : Data X G S) : P (solve M S 0 f) = f.1 := by
  rw [solve_apply, map_add, h.anchor, add_comm, sub_add_cancel]

theorem Right.step (h : Right M) (f : Data X G S) (i : ↥S) :
    R (solve M S (i.val+1) f) - L (solve M S i.val f) = f.2 i := by
  rw [solve_apply, solve_apply, map_add, map_add, h.fixed, add_sub_add_right_eq_sub]
  rw [part_apply, part_apply, map_sum, map_sum, ← sum_sub_distrib]
  simp only [h.impulse, Subtype.val_inj, sum_ite_eq, mem_univ, ite_true]

end

variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L R : H →L[ℝ] G} {P : H →L[ℝ] X} {γ ρ K : ℝ} {M : Mode L R P ρ K}
    {S : Finset ℤ}

/-- Dilation between the discounted and ordinary finite data. -/
def tilt (X G : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (S : Finset ℤ) (γ : ℝ) :
    Data X G S →L[ℝ] Data X G S :=
  (ContinuousLinearMap.fst ℝ X (↥S → G)).prod (ContinuousLinearMap.pi
    (fun j : ↥S => discount γ j.val •
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ X (↥S → G)))))

theorem tilt_cancel (f : Data X G S) (γ : ℝ) :
    tilt X G S (-γ) (tilt X G S γ f) = f := by
  refine Prod.ext rfl (funext fun j => ?_)
  change discount (-γ) j.val • discount γ j.val • f.2 j = f.2 j
  rw [discount, discount, neg_mul, Real.exp_neg, inv_smul_smul₀ (exp_pos _).ne']

def extend (S : Finset ℤ) (u : ↥S → G) (j : ℤ) := if h : j ∈ S then u ⟨j,h⟩ else 0

theorem part_sum (M : Mode L R P ρ K) (f : Data X G S) (i : ℤ) :
    part M S i f = ∑ j ∈ S, M.row i j (extend S f.2 j) := by
  rw [part_apply, ← sum_coe_sort S (fun j => M.row i j (extend S f.2 j))]
  refine sum_congr rfl fun j _ => ?_
  rw [extend, dite_eq_left j.property]

theorem part_bound (hγ : 0 < γ) (hρ : γ < ρ) (hK : 0 ≤ K)
    (M : Mode L R P ρ K) (f : Data X G S) (i : ℤ) :
    ‖part M S i (tilt X G S γ f)‖ ≤
      modeCost ρ K * (sumCost (ρ-γ) + sumCost γ) * ‖f‖ * discount γ i := by
  let u := extend S (tilt X G S γ f).2
  have hu (j : ℤ) : ‖u j‖ ≤ ‖f‖ * discount γ j := by
    unfold u extend
    split
    · next hj =>
      change ‖discount γ j • f.2 ⟨j,hj⟩‖ ≤ _
      rw [norm_smul_of_nonneg (discount_pos _ _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm f.2 _).trans
        (by rw [Prod.norm_def f]; exact le_max_right _ _)) (discount_pos _ _).le
    rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) (discount_pos _ _).le
  rw [part_sum]
  have hc := hK.trans (modeCost_ge ρ hK)
  exact ((M.response hK).kernel.bound hγ hρ hc (norm_nonneg _) hu S i).trans_eq (by ring)

def cost (γ ρ K Q : ℝ) :=
  let U := modeCost ρ K * (sumCost (ρ-γ) + sumCost γ)
  U + K * (1+Q*U)

theorem cost_nonneg (hγ : 0 < γ) (hρ : γ < ρ) (hK : 0 ≤ K) {Q : ℝ} (hQ : 0 ≤ Q) :
    0 ≤ cost γ ρ K Q := by
  have hs := (sumCost_pos (sub_pos.mpr hρ)).le
  have ht := (sumCost_pos hγ).le
  have hc := hK.trans (modeCost_ge ρ hK)
  unfold cost
  positivity

theorem bound (hγ : 0 < γ) (hρ : γ < ρ) (hK : 0 ≤ K)
    (M : Mode L R P ρ K) (f : Data X G S) (i : ℤ) :
    ‖solve M S i (tilt X G S γ f)‖ ≤ cost γ ρ K ‖P‖ * ‖f‖ * discount γ i := by
  let U := modeCost ρ K * (sumCost (ρ-γ) + sumCost γ)
  have hu : 0 ≤ U := mul_nonneg (hK.trans (modeCost_ge _ hK))
    (add_nonneg (sumCost_pos (sub_pos.mpr hρ)).le (sumCost_pos hγ).le)
  have h₁ : ‖part M S 0 (tilt X G S γ f)‖ ≤ U * ‖f‖ := by
    simpa only [discount, Int.natAbs_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      using part_bound hγ hρ hK M f 0
  have h₂ : ‖(tilt X G S γ f).1‖ ≤ ‖f‖ := by
    rw [Prod.norm_def f]; exact le_max_left _ _
  have hp := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
  have hv := (norm_sub_le _ _).trans (add_le_add h₂ hp)
  have ha := (M.anchor.le_opNorm _).trans (mul_le_mul M.anchor_bound hv (norm_nonneg _) hK)
  have hm := ha.trans (le_mul_of_one_le_right (by positivity) (discount_one hγ.le i))
  rw [solve_apply]
  refine (norm_add_le _ _).trans ((add_le_add (part_bound hγ hρ hK M f i) hm).trans_eq ?_)
  unfold cost U
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent
