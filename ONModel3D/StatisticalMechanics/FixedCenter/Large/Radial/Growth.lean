module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Upper

/-! The bound for the first moment at a new site,
uniform-phase-diagram/arm/radial.md, lines 114–120. Each part of the hyperbolic
sine is compared with a multiple of one neighbouring coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection
open Sign (flip unit unit_eq flip_hidden)

theorem mul_sinh_le {x α : ℝ} (hx : |x| ≤ 1) (hα : 0 ≤ α) :
    x * Real.sinh (α * x) ≤ α * Real.exp α := by
  have h1 : |α * x| ≤ α := by
    rw [abs_mul, abs_of_nonneg hα]
    exact mul_le_of_le_one_right hα hx
  calc x * Real.sinh (α * x) ≤ |x| * |Real.sinh (α * x)| := by
        rw [← abs_mul]
        exact le_abs_self _
    _ ≤ 1 * (|α * x| * Real.exp |α * x|) :=
        mul_le_mul hx (abs_sinh_le _) (abs_nonneg _) zero_le_one
    _ ≤ 1 * (α * Real.exp α) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_one
        exact mul_le_mul h1 (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le hα
    _ = _ := one_mul _

theorem cosh_le_of_abs {x α : ℝ} (hx : |x| ≤ α) : Real.cosh x ≤ Real.exp α :=
  (cosh_le_exp x).trans (Real.exp_le_exp.mpr hx)

/-- The scalar bound for one part. -/
theorem part_le {x α β A K r B C : ℝ} (hx : |x| ≤ 1) (hα : 0 ≤ α) (hB : |B| ≤ β) (hC : |C| ≤ A)
    (h : α + β + A ≤ 5 * K * r) :
    x * Real.sinh (α * x) * (Real.exp B * Real.cosh C) ≤ α * Real.exp (5 * K * r) := by
  have h1 : Real.exp B * Real.cosh C ≤ Real.exp (β + A) := by
    rw [Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self B).trans hB)) (cosh_le_of_abs hC)
      (Real.cosh_pos _).le (Real.exp_pos _).le
  calc _ ≤ α * Real.exp α * (Real.exp B * Real.cosh C) :=
        mul_le_mul_of_nonneg_right (mul_sinh_le hx hα)
          (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
    _ ≤ α * Real.exp α * Real.exp (β + A) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hα (Real.exp_pos _).le)
    _ = α * Real.exp (α + β + A) := by rw [mul_assoc, ← Real.exp_add, add_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hα

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
  {N : ℕ+} {a b : Fin N} {d : ℕ} {k K : ℝ}

namespace Frame

variable {M : Frame I E P}

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq P] [Fintype P] in
theorem abs_side_le (hM : M.Ferromagnetic) (p : P) (σ : I ⊕ P → Spin N) :
    |M.side a p σ| ≤ 2 * M.strength p := by
  rw [side, abs_mul, abs_of_nonneg (hM.strength p), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (hM.strength p)
  linarith only [abs_erase_le (a := a) σ (Sum.inr p) (Sum.inl (M.left p)),
    abs_erase_le (a := a) σ (Sum.inr p) (Sum.inl (M.right p))]

/-- One part of the first moment, odd in the coordinate `y` of one neighbour. -/
def portion (M : Frame I E P) (a : Fin N) (p : P) (r : ℝ) (i j : I) (σ : I ⊕ P → Spin N) : ℝ :=
  (σ (Sum.inr p)).val a * Real.sinh (r * M.strength p * (σ (Sum.inl i)).val a *
    (σ (Sum.inr p)).val a) * (Real.exp (r * M.side a p σ) *
      Real.cosh (r * M.pull * (σ (Sum.inr p)).val a)) *
        Real.cosh (r * M.strength p * (σ (Sum.inl j)).val a * (σ (Sum.inr p)).val a)

omit [Fintype E] [Fintype P] [Fintype I] [DecidableEq I] [DecidableEq P] in
theorem portion_flip (a : Fin N) (p : P) (r : ℝ) (i j : I) (ε : I ⊕ P → ℤˣ)
    (σ : I ⊕ P → Spin N) : M.portion a p r i j (flip a ε σ) =
      unit (ε (Sum.inl i)) * M.portion a p r i j σ := by
  simp only [portion, side_flip, flip_hidden]
  rcases unit_eq (ε (Sum.inr p)) with h1 | h1 <;> rcases unit_eq (ε (Sum.inl i)) with h2 | h2 <;>
    rcases unit_eq (ε (Sum.inl j)) with h3 | h3 <;> rw [h1, h2, h3] <;>
    simp only [one_mul, neg_mul, mul_neg, neg_neg, Real.sinh_neg, Real.cosh_neg]

omit [Fintype E] [Fintype P] [Fintype I] [DecidableEq I] [DecidableEq P] in
theorem continuous_axis (j : I ⊕ P) (l : Fin N) : Continuous fun σ : I ⊕ P → Spin N => (σ j).val l :=
  (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp (continuous_subtypeVal.comp (continuous_apply j))

omit [Fintype E] [Fintype P] [Fintype I] [DecidableEq I] [DecidableEq P] in
theorem continuous_side (a : Fin N) (p : P) : Continuous (M.side a p) :=
  continuous_const.mul ((continuous_finsetSum _ fun k _ => (continuous_axis _ k).mul
    (continuous_axis _ k)).add (continuous_finsetSum _ fun k _ => (continuous_axis _ k).mul
      (continuous_axis _ k)))

omit [Fintype E] [Fintype P] [Fintype I] [DecidableEq I] [DecidableEq P] in
theorem continuous_portion (a : Fin N) (p : P) (r : ℝ) (i j : I) :
    Continuous (M.portion a p r i j) := by
  have hx := continuous_axis (N := N) (Sum.inr p : I ⊕ P) a
  have hy (i : I) := continuous_axis (N := N) (Sum.inl i : I ⊕ P) a
  have hs := continuous_side (M := M) a p
  exact ((hx.mul (Real.continuous_sinh.comp ((continuous_const.mul (hy i)).mul hx))).mul
    ((continuous_const.mul hs).rexp.mul (Real.continuous_cosh.comp (continuous_const.mul hx)))).mul
      (Real.continuous_cosh.comp ((continuous_const.mul (hy j)).mul hx))

omit [Fintype E] [Fintype P] [Fintype I] [DecidableEq I] [DecidableEq P] in
theorem abs_axis_le (σ : I ⊕ P → Spin N) (j : I ⊕ P) (l : Fin N) : |(σ j).val l| ≤ 1 := by
  have := abs_ev_X_le (j, l) σ
  rwa [ev_X] at this

theorem integral_portion_le (hM : M.Admissible d k K) (a : Fin N) {t : P → ℝ} (ht : ∀ p, 0 ≤ t p)
    (p : P) {r : ℝ} (hr : 0 ≤ r) (i j : I) :
    ∫ σ, M.portion a p r i j σ * Real.exp (ev (M.action a t) σ) ∂prior (I ⊕ P) N ≤
      r * Real.exp (5 * K * r) * M.strength p * M.moment a (X (Sum.inl i, a)) t := by
  let c := r * Real.exp (5 * K * r) * M.strength p
  have hs := hM.strength p
  have hsK := hM.upper p
  have hc : Continuous fun σ : I ⊕ P → Spin N => c * (σ (Sum.inl i)).val a - M.portion a p r i j σ :=
    (continuous_const.mul (continuous_axis _ a)).sub (continuous_portion a p r i j)
  have h := integral_signed_nonneg (u := M.tail) (v := M.head) (hM.toFerromagnetic.bond ht)
    (hM.toFerromagnetic.tilt ht) (Sum.inl i) hc (fun ε σ => by
      rw [portion_flip, flip_hidden]
      ring) fun σ hσ => by
      rw [sub_nonneg]
      have hx := abs_axis_le σ (Sum.inr p) a
      have hy := abs_axis_le σ (Sum.inl i) a
      have hz := abs_axis_le σ (Sum.inl j) a
      have hrs : 0 ≤ r * M.strength p := mul_nonneg hr hs
      have hrK : r * M.strength p ≤ r * K := mul_le_mul_of_nonneg_left hsK hr
      have h1 := part_le (x := (σ (Sum.inr p)).val a)
        (α := r * M.strength p * (σ (Sum.inl i)).val a) (B := r * M.side a p σ)
        (β := 2 * (r * K)) (C := r * M.pull * (σ (Sum.inr p)).val a) (A := r * K) (K := K)
        (r := r * (4 / 5)) hx (mul_nonneg hrs hσ) (by
          rw [abs_mul, abs_of_nonneg hr]
          have := mul_le_mul_of_nonneg_left (abs_side_le (a := a) hM.toFerromagnetic p σ) hr
          linarith only [this, hrK]) (by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hr hM.pull)]
          refine (mul_le_of_le_one_right (mul_nonneg hr hM.pull) hx).trans ?_
          exact mul_le_mul_of_nonneg_left (hM.pull_le.trans hM.one_le) hr) (by
          have := mul_le_of_le_one_right hrs ((le_abs_self _).trans hy)
          linarith only [this, hrK])
      have h2 : Real.cosh (r * M.strength p * (σ (Sum.inl j)).val a * (σ (Sum.inr p)).val a) ≤
          Real.exp (r * K) := by
        refine cosh_le_of_abs ?_
        rw [mul_assoc, abs_mul, abs_of_nonneg hrs, abs_mul]
        exact (mul_le_of_le_one_right hrs ((mul_le_mul hz hx (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))).trans hrK
      have h3 : 0 ≤ r * M.strength p * (σ (Sum.inl i)).val a * Real.exp (5 * K * (r * (4 / 5))) :=
        mul_nonneg (mul_nonneg hrs hσ) (Real.exp_pos _).le
      refine (mul_le_mul h1 h2 (Real.cosh_pos _).le h3).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.exp_add]
      simp only [c]
      ring_nf
  have he : ∫ σ, (c * (σ (Sum.inl i)).val a - M.portion a p r i j σ) *
      Real.exp (ev (act a M.tail M.head (M.bond t) (M.tilt t) 0) σ) ∂prior (I ⊕ P) N =
      c * M.moment a (X (Sum.inl i, a)) t -
        ∫ σ, M.portion a p r i j σ * Real.exp (ev (M.action a t) σ) ∂prior (I ⊕ P) N := by
    rw [moment_apply, total, ← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      dsimp only
      rw [ev_X, sub_mul, mul_assoc]
      rfl
    · exact (Projection.integrable_weight _ (continuous_ev _)).const_mul _
    · exact Projection.integrable_weight _ (continuous_portion a p r i j)
  rw [he] at h
  linarith only [h]

/-- The first moment at a new site is small of first order in its length. -/
theorem moment_axis_le (hM : M.Admissible d k K) (a : Fin N) {t : P → ℝ} (ht : ∀ p, 0 ≤ t p)
    (p : P) {r : ℝ} (hr : 0 ≤ r) : M.moment a (X (Sum.inr p, a)) (Function.update t p r) ≤
      r * Real.exp (5 * K * r) * M.push a p t := by
  let s := Function.update t p 0
  have hs : ∀ q, 0 ≤ s q := update_nonneg ht p le_rfl
  let c := r * Real.exp (5 * K * r)
  let T (σ : I ⊕ P → Spin N) : ℝ := (σ (Sum.inr p)).val a *
    Real.sinh (r * M.pull * (σ (Sum.inr p)).val a) * (Real.exp (r * M.side a p σ) *
      Real.cosh (r * M.strength p * (σ (Sum.inr p)).val a * ((σ (Sum.inl (M.left p))).val a +
        (σ (Sum.inl (M.right p))).val a)))
  have hx := continuous_axis (N := N) (Sum.inr p : I ⊕ P) a
  have hy (i : I) := continuous_axis (N := N) (Sum.inl i : I ⊕ P) a
  have hT : Continuous T := (hx.mul (Real.continuous_sinh.comp (continuous_const.mul hx))).mul
    ((continuous_const.mul (continuous_side a p)).rexp.mul (Real.continuous_cosh.comp
      ((continuous_const.mul hx).mul ((hy _).add (hy _)))))
  let w (σ : I ⊕ P → Spin N) := Real.exp (ev (M.action a s) σ)
  have hT1 : ∫ σ, T σ * w σ ∂prior (I ⊕ P) N ≤ c * M.pull * M.moment a 1 s := by
    rw [moment_apply, total, ← integral_const_mul]
    refine integral_mono (Projection.integrable_weight _ hT) ((Projection.integrable_weight _ (continuous_ev _)).const_mul _)
      fun σ => ?_
    dsimp only
    rw [ev_one, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hrs : 0 ≤ r * M.strength p := mul_nonneg hr (hM.strength p)
    have hrK : r * M.strength p ≤ r * K := mul_le_mul_of_nonneg_left (hM.upper p) hr
    have hrp : r * M.pull ≤ r * K := mul_le_mul_of_nonneg_left (hM.pull_le.trans hM.one_le) hr
    refine (part_le (abs_axis_le σ _ a) (mul_nonneg hr hM.pull) (β := 2 * (r * K))
      (A := 2 * (r * K)) (K := K) (r := r) ?_ ?_ ?_).trans (le_of_eq ?_)
    · rw [abs_mul, abs_of_nonneg hr]
      have := mul_le_mul_of_nonneg_left (abs_side_le (a := a) hM.toFerromagnetic p σ) hr
      linarith only [this, hrK]
    · rw [mul_assoc, abs_mul, abs_of_nonneg hrs, abs_mul]
      have h1 : |(σ (Sum.inr p)).val a| * |(σ (Sum.inl (M.left p))).val a +
          (σ (Sum.inl (M.right p))).val a| ≤ 1 * 2 := by
        refine mul_le_mul (abs_axis_le σ _ a) ((abs_add_le _ _).trans ?_) (abs_nonneg _) zero_le_one
        linarith only [abs_axis_le σ (Sum.inl (M.left p)) a, abs_axis_le σ (Sum.inl (M.right p)) a]
      have h2 := mul_le_mul_of_nonneg_left h1 hrs
      linarith only [h2, hrK]
    · linarith only [hrp]
    · simp only [c]
      ring
  have h1 := integral_portion_le hM a hs p hr (M.left p) (M.right p)
  have h2 := integral_portion_le hM a hs p hr (M.right p) (M.left p)
  have h3 : M.moment a (X (Sum.inr p, a)) (Function.update t p r) =
      ∫ σ, T σ * w σ ∂prior (I ⊕ P) N +
        ∫ σ, M.portion a p r (M.left p) (M.right p) σ * w σ ∂prior (I ⊕ P) N +
        ∫ σ, M.portion a p r (M.right p) (M.left p) σ * w σ ∂prior (I ⊕ P) N := by
    have i1 := Projection.integrable_weight (M.action a s) hT
    have i2 := Projection.integrable_weight (M.action a s)
      (continuous_portion (M := M) a p r (M.left p) (M.right p))
    have i3 := Projection.integrable_weight (M.action a s)
      (continuous_portion (M := M) a p r (M.right p) (M.left p))
    have q1 : ∫ σ, T σ * w σ + M.portion a p r (M.left p) (M.right p) σ * w σ ∂prior (I ⊕ P) N =
        _ := integral_add i1 i2
    have q2 : ∫ σ, T σ * w σ + M.portion a p r (M.left p) (M.right p) σ * w σ +
        M.portion a p r (M.right p) (M.left p) σ * w σ ∂prior (I ⊕ P) N = _ :=
      integral_add (i1.add i2) i3
    refine Eq.trans ?_ (q2.trans (congrArg (· + _) q1))
    rw [moment_axis_eq]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    let x := (σ (Sum.inr p)).val a
    let y := (σ (Sum.inl (M.left p))).val a
    let z := (σ (Sum.inl (M.right p))).val a
    have e1 : r * (x * (M.strength p * (y + z) + M.pull)) =
        r * M.pull * x + (r * M.strength p * y * x + r * M.strength p * z * x) := by ring
    have e2 : r * M.strength p * x * (y + z) = r * M.strength p * y * x + r * M.strength p * z * x := by
      ring
    change x * Real.exp (r * M.side a p σ) * Real.sinh (r * (x * (M.strength p * (y + z) + M.pull))) *
      w σ = x * Real.sinh (r * M.pull * x) * (Real.exp (r * M.side a p σ) *
        Real.cosh (r * M.strength p * x * (y + z))) * w σ +
        x * Real.sinh (r * M.strength p * y * x) * (Real.exp (r * M.side a p σ) *
          Real.cosh (r * M.pull * x)) * Real.cosh (r * M.strength p * z * x) * w σ +
        x * Real.sinh (r * M.strength p * z * x) * (Real.exp (r * M.side a p σ) *
          Real.cosh (r * M.pull * x)) * Real.cosh (r * M.strength p * y * x) * w σ
    rw [e1, e2, Real.sinh_add (r * M.pull * x), Real.sinh_add (r * M.strength p * y * x)]
    ring
  rw [h3, push_eq]
  change _ ≤ c * (M.strength p * (M.moment a _ s + M.moment a _ s) + M.pull * M.moment a 1 s)
  change ∫ σ, M.portion a p r (M.left p) (M.right p) σ * w σ ∂prior (I ⊕ P) N ≤ c * _ * _ at h1
  change ∫ σ, M.portion a p r (M.right p) (M.left p) σ * w σ ∂prior (I ⊕ P) N ≤ c * _ * _ at h2
  linarith only [hT1, h1, h2]

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
