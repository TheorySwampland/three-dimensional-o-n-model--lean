module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Drift
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Fourth

/-! Lower bounds at one new site compared with length zero, and the comparison
of the first and second moments of the force on it,
uniform-phase-diagram/arm/radial.md, lines 102–120. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
  {N : ℕ+} {a b : Fin N} {d : ℕ} {k K : ℝ}

namespace Frame

variable {M : Frame I E P}

omit [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] in
theorem update_nonneg {t : P → ℝ} (ht : ∀ p, 0 ≤ t p) (p : P) {r : ℝ} (hr : 0 ≤ r) (q : P) :
    0 ≤ Function.update t p r q := by
  by_cases h : q = p
  · subst h
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact ht q

/-- The first moment of the force at length zero. -/
def push (M : Frame I E P) (a : Fin N) (p : P) (t : P → ℝ) : ℝ :=
  M.moment a (M.force a p a) (Function.update t p 0)

/-- The difference of the second moments of the force at length zero. -/
def twist (M : Frame I E P) (a b : Fin N) (p : P) (t : P → ℝ) : ℝ :=
  M.moment a (M.force a p a ^ 2 - M.force a p b ^ 2) (Function.update t p 0)

omit [DecidableEq I] [DecidableEq P] [Fintype I] [Fintype E] [Fintype P] in
theorem positive_lean (hM : M.Ferromagnetic) (a : Fin N) (p : P) :
    Positive (M.lean a p : Poly (I ⊕ P) N) := by
  rw [lean_eq]
  exact ((positive_C (hM.strength p)).mul ((Positive.sum fun k _ =>
    (positive_X _).mul (positive_X _)).add (Positive.sum fun k _ =>
      (positive_X _).mul (positive_X _)))).add ((positive_C hM.pull).mul (positive_X _))

omit [DecidableEq I] [DecidableEq P] [Fintype I] [Fintype E] [Fintype P] in
theorem aligned_lean (hM : M.Ferromagnetic) (hab : a ≠ b) (p : P) :
    Aligned a b (M.lean a p : Poly (I ⊕ P) N) := by
  rw [lean_eq]
  exact ((aligned_C (hM.strength p)).mul ((aligned_contact hab _ _).add
    (aligned_contact hab _ _))).add ((aligned_C hM.pull).mul (aligned_first _))

omit [DecidableEq I] [DecidableEq P] in
theorem positive_action (hM : M.Ferromagnetic) (a : Fin N) {t : P → ℝ} (ht : ∀ p, 0 ≤ t p) :
    Positive (M.action a t : Poly (I ⊕ P) N) :=
  positive_act (u := M.tail) (v := M.head) (hM.bond ht) (hM.tilt ht)

omit [DecidableEq I] [DecidableEq P] in
theorem aligned_action (hM : M.Ferromagnetic) (hab : a ≠ b) {t : P → ℝ} (ht : ∀ p, 0 ≤ t p) :
    Aligned a b (M.action a t : Poly (I ⊕ P) N) :=
  aligned_act (u := M.tail) (v := M.head) hab (hM.bond ht) (hM.tilt ht)

omit [DecidableEq I] in
theorem partition_mono (hM : M.Ferromagnetic) (a : Fin N) {t : P → ℝ} (ht : ∀ p, 0 ≤ t p) (p : P)
    {r : ℝ} (hr : 0 ≤ r) :
    M.moment a 1 (Function.update t p 0) ≤ M.moment a 1 (Function.update t p r) := by
  rw [moment_apply, moment_apply, M.action_update a t p r]
  exact total_mono (positive_action hM a (update_nonneg ht p le_rfl)) ((positive_C hr).mul (positive_lean hM a p)) positive_one

/-- The second moment along the field grows at least as the fourth power of the length. -/
theorem twist_le_dif (hM : M.Ferromagnetic) (hab : a ≠ b) {t : P → ℝ} (ht : ∀ p, 0 ≤ t p) (p : P)
    {r : ℝ} (hr : 0 ≤ r) : r ^ 4 / (N * (N + 2)) * M.twist a b p t ≤
      M.dif a b (Sum.inr p) (Sum.inr p) (Function.update t p r) := by
  have h0 := update_nonneg ht p le_rfl
  have h1 := sum_total_le_aligned hab (aligned_action hM hab h0)
    ((aligned_C hr).mul (aligned_lean hM hab p)) (aligned_pairing hab (Sum.inr p) (Sum.inr p)) {2}
  have h2 := total_square_link (a := a) (b := b) (M.free_action a t p) (M.free_force a p p)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr N.pos
  rw [Finset.sum_singleton, show pairing a b (Sum.inr p) (Sum.inr p) * (C r * M.lean a p) ^ 2 =
      C (r ^ 2) * ((X (Sum.inr p, a) ^ 2 - X (Sum.inr p, b) ^ 2) *
        link (Sum.inr p) (M.force a p) ^ 2) by
    rw [pairing, C_pow, lean]
    ring, total_C_mul] at h1
  have h3 : total (M.action a (Function.update t p 0)) ((X (Sum.inr p, a) ^ 2 -
      X (Sum.inr p, b) ^ 2) * link (Sum.inr p) (M.force a p) ^ 2) =
        2 / (N * (N + 2)) * M.twist a b p t := by
    rw [twist, moment_apply, div_mul_eq_mul_div, eq_div_iff (by positivity), ← h2]
    ring
  change _ * (r ^ 2 * total (M.action a (Function.update t p 0)) _) ≤
    total (M.action a (Function.update t p 0) + _) _ at h1
  rw [h3, ← action_update] at h1
  rw [dif, ContinuousMap.mul_apply, ContinuousMap.mul_apply, arm_new, Function.update_self,
    moment_apply]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (mul_nonneg hr hr))
  norm_num
  ring

omit [DecidableEq I] in
theorem push_eq (M : Frame I E P) (a : Fin N) (p : P) (t : P → ℝ) : M.push a p t =
    M.strength p * (M.moment a (X (Sum.inl (M.left p), a)) (Function.update t p 0) +
      M.moment a (X (Sum.inl (M.right p), a)) (Function.update t p 0)) +
        M.pull * M.moment a 1 (Function.update t p 0) := by
  rw [push, force, ite_eq_left rfl, moment_add, moment_C_mul, moment_add,
    ← mul_one (C M.pull : Poly (I ⊕ P) N), moment_C_mul]
  rfl

omit [DecidableEq I] [DecidableEq P] in
theorem axis_nonneg (hM : M.Ferromagnetic) (a : Fin N) {t : P → ℝ} (ht : ∀ p, 0 ≤ t p)
    (j : I ⊕ P) : 0 ≤ M.moment a (X (j, a)) t :=
  total_nonneg (positive_action hM a ht) (positive_X _)

omit [DecidableEq I] in
theorem twist_eq (M : Frame I E P) (hab : a ≠ b) (p : P) (t : P → ℝ) : M.twist a b p t =
    M.strength p ^ 2 * (M.moment a (pairing a b (Sum.inl (M.left p)) (Sum.inl (M.left p)))
        (Function.update t p 0) +
      M.moment a (pairing a b (Sum.inl (M.right p)) (Sum.inl (M.right p))) (Function.update t p 0) +
      2 * M.moment a (pairing a b (Sum.inl (M.left p)) (Sum.inl (M.right p)))
        (Function.update t p 0)) +
    2 * M.pull * M.push a p t - M.pull ^ 2 * M.moment a 1 (Function.update t p 0) := by
  have h : M.force a p a ^ 2 - M.force a p b ^ 2 = C (M.strength p ^ 2) *
      (pairing a b (Sum.inl (M.left p)) (Sum.inl (M.left p)) +
        pairing a b (Sum.inl (M.right p)) (Sum.inl (M.right p)) +
          C 2 * pairing a b (Sum.inl (M.left p)) (Sum.inl (M.right p))) +
      C (2 * M.pull) * M.force a p a - C (M.pull ^ 2) * 1 := by
    rw [force, force, ite_eq_left rfl, ite_eq_right hab.symm, pairing, pairing, pairing, C_mul,
      C_pow, C_pow, show (C 2 : Poly (I ⊕ P) N) = 2 from map_ofNat C 2]
    ring
  rw [twist, h, moment_sub, moment_add, moment_C_mul, moment_C_mul, moment_C_mul, moment_add,
    moment_add, moment_C_mul]
  rfl

omit [DecidableEq I] in
/-- The fourth power of the first moment against the second moment. -/
theorem push_pow_four_le (hM : M.Admissible d k K) (hab : a ≠ b) {t : P → ℝ}
    (ht : ∀ p, 0 ≤ t p) (p : P) :
    M.pull * M.push a p t ≤ M.twist a b p t ∧
      M.push a p t ^ 4 ≤ 27 * K ^ 2 * (M.twist a b p t * M.moment a 1 (Function.update t p 0) ^ 3) := by
  let s := Function.update t p 0
  have h0 : ∀ q, 0 ≤ s q := update_nonneg ht p le_rfl
  have hF := hM.toFerromagnetic
  let z := M.moment a 1 s
  have hz : 0 < z := M.moment_pos a s
  let x := M.moment a (X (Sum.inl (M.left p), a)) s
  let y := M.moment a (X (Sum.inl (M.right p), a)) s
  let A := M.moment a (pairing a b (Sum.inl (M.left p)) (Sum.inl (M.left p))) s
  let B := M.moment a (pairing a b (Sum.inl (M.right p)) (Sum.inl (M.right p))) s
  let D := M.moment a (pairing a b (Sum.inl (M.left p)) (Sum.inl (M.right p))) s
  have hx : 0 ≤ x := axis_nonneg hF a h0 _
  have hy : 0 ≤ y := axis_nonneg hF a h0 _
  have hpair (i j : I ⊕ P) : 0 ≤ M.moment a (pairing a b i j) s :=
    total_nonneg_aligned hab (aligned_action hF hab h0) (aligned_pairing hab i j)
  have hfour (j : I ⊕ P) : M.moment a (X (j, a)) s ^ 4 ≤ M.moment a (pairing a b j j) s * z ^ 3 := by
    rw [M.moment_eq a s (X (j, a)) fun σ => ev_X _ _, M.moment_eq a s (pairing a b j j)
      (F := fun σ => (σ j).val a ^ 2 - (σ j).val b ^ 2) fun σ => by
        rw [pairing, ev_sub, ev_mul, ev_mul, ev_X, ev_X]; ring]
    have h := mul_le_mul_of_nonneg_left (mean_pow_four_le (u := M.tail) (v := M.head) hab
      (hF.bond h0) (hF.tilt h0) j) (pow_pos hz 4).le
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ring
  have h1 : M.push a p t = M.strength p * (x + y) + M.pull * z := M.push_eq a p t
  have h2 : M.twist a b p t = M.strength p ^ 2 * (A + B + 2 * D) + 2 * M.pull * M.push a p t -
      M.pull ^ 2 * z := M.twist_eq hab p t
  have hA : 0 ≤ A := hpair _ _
  have hB : 0 ≤ B := hpair _ _
  have hD : 0 ≤ D := hpair _ _
  have hs := hM.strength p
  have hsK := hM.upper p
  have hK := hM.one_le
  have hp := hM.pull
  have hp1 := hM.pull_le
  have h3 : M.strength p ^ 2 * (A + B) + M.pull * M.push a p t ≤ M.twist a b p t := by
    rw [h2, h1]
    have e1 : 0 ≤ M.strength p ^ 2 * D := by positivity
    have e2 : 0 ≤ M.pull * (M.strength p * (x + y)) := by positivity
    nlinarith only [e1, e2]
  have h4 : 0 ≤ M.strength p ^ 2 * (A + B) := by positivity
  refine ⟨by linarith only [h3, h4], ?_⟩
  have e1 : (M.strength p * (x + y) + M.pull * z) ^ 4 ≤
      27 * ((M.strength p * x) ^ 4 + (M.strength p * y) ^ 4 + (M.pull * z) ^ 4) := by
    let f := M.strength p * x
    let g := M.strength p * y
    let h := M.pull * z
    have q1 : (f + g + h) ^ 2 ≤ 3 * (f ^ 2 + g ^ 2 + h ^ 2) := by
      nlinarith only [sq_nonneg (f - g), sq_nonneg (g - h), sq_nonneg (f - h)]
    have q2 : (f ^ 2 + g ^ 2 + h ^ 2) ^ 2 ≤ 3 * (f ^ 4 + g ^ 4 + h ^ 4) := by
      nlinarith only [sq_nonneg (f ^ 2 - g ^ 2), sq_nonneg (g ^ 2 - h ^ 2), sq_nonneg (f ^ 2 - h ^ 2)]
    have q3 := pow_le_pow_left₀ (sq_nonneg _) q1 2
    calc _ = ((f + g + h) ^ 2) ^ 2 := by ring
      _ ≤ (3 * (f ^ 2 + g ^ 2 + h ^ 2)) ^ 2 := q3
      _ = 9 * (f ^ 2 + g ^ 2 + h ^ 2) ^ 2 := by ring
      _ ≤ _ := by linarith only [q2]
  have hK2 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK
  have hs4 : M.strength p ^ 4 ≤ K ^ 2 * M.strength p ^ 2 := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hsK 2) (sq_nonneg (M.strength p))
    calc _ = M.strength p ^ 2 * M.strength p ^ 2 := by ring
      _ ≤ _ := this
  have hz3 : 0 < z ^ 3 := pow_pos hz 3
  have e2 : (M.strength p * x) ^ 4 ≤ K ^ 2 * M.strength p ^ 2 * (A * z ^ 3) := by
    rw [mul_pow]
    exact mul_le_mul hs4 (hfour _) (by positivity) (by positivity)
  have e3 : (M.strength p * y) ^ 4 ≤ K ^ 2 * M.strength p ^ 2 * (B * z ^ 3) := by
    rw [mul_pow]
    exact mul_le_mul hs4 (hfour _) (by positivity) (by positivity)
  have e4 : (M.pull * z) ^ 4 ≤ K ^ 2 * (M.pull * M.push a p t * z ^ 3) := by
    have q1 : M.pull * z ≤ M.push a p t := by
      rw [h1]
      exact le_add_of_nonneg_left (by positivity)
    have q2 : M.pull ^ 3 ≤ M.pull := by
      calc M.pull ^ 3 ≤ M.pull ^ 1 := pow_le_pow_of_le_one hp hp1 (by norm_num)
        _ = M.pull := pow_one _
    have q3 : (M.pull * z) ^ 4 ≤ M.pull * M.push a p t * z ^ 3 := by
      calc (M.pull * z) ^ 4 = M.pull ^ 3 * (M.pull * z) * z ^ 3 := by ring
        _ ≤ M.pull * M.push a p t * z ^ 3 := mul_le_mul_of_nonneg_right
            (mul_le_mul q2 q1 (by positivity) hp) hz3.le
    exact q3.trans (le_mul_of_one_le_left ((by positivity : (0 : ℝ) ≤ (M.pull * z) ^ 4).trans q3) hK2)
  rw [h1]
  refine e1.trans ?_
  have e5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hz3.le)
    (by positivity : (0 : ℝ) ≤ K ^ 2)
  change _ ≤ 27 * K ^ 2 * (_ * z ^ 3)
  nlinarith only [e2, e3, e4, e5]

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
