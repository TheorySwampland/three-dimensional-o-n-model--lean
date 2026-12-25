module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Step

/-! The positions of the slab principle, item 3 of the survey: an observable in a slab and one
observable on each side of it, which are moved outwards along the axis `a` and along the
diagonals of the axes `a` and `b`. The two outer observables are arbitrary, only bounds of
reflected squares are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {κ δ L c M : ℝ} {R w : ℕ}
  {A : Finset Site} {O : SpinConfiguration N → ℂ} {B : Bool → Finset Site}
  {X : Bool → SpinConfiguration N → ℂ} {a b : Fin 3} {s : ℤ}

/-- The sign of a side, `true` is the upper side. -/
def sgn (t : Bool) : ℤ := if t then 1 else -1

theorem sgn_mem (t : Bool) : ((sgn t : ℤ) : ℝ) = 1 ∨ ((sgn t : ℤ) : ℝ) = -1 := by
  cases t <;> simp [sgn]

/-- The shift of the side `t` by `p` steps along the axis `a` and `q` diagonal steps. -/
def go (a b : Fin 3) (s : ℤ) (w : ℕ) (t : Bool) (p q : ℤ) : Site := fun l =>
  if l = a then sgn t * ((p + q) * w) else if l = b then s * (q * w) else 0

/-- The observable `O` of the sites `A` in the slab `|x a - c * R| ≤ δ * R` and the observables
`X t` of the sites `B t` outside the slab of twice the width. The step `w` is a fraction of
the radius. -/
structure Scene (κ δ L c : ℝ) (R w : ℕ) (A : Finset Site) (O : SpinConfiguration N → ℂ)
    (B : Bool → Finset Site) (X : Bool → SpinConfiguration N → ℂ) (a b : Fin 3) (s : ℤ) :
    Prop where
  ne : a ≠ b
  sign : s = 1 ∨ s = -1
  pos : 0 < κ
  le : κ ≤ δ
  center : |c| ≤ L
  size : 16 ≤ κ * R
  lower : κ * R / 16 ≤ w
  upper : (w:ℝ) ≤ κ * R / 8
  smooth : Continuous O
  local_ : ∀ σ τ, Set.EqOn σ τ A → O σ = O τ
  smooth' : ∀ t, Continuous (X t)
  local' : ∀ t σ τ, Set.EqOn σ τ (B t) → X t σ = X t τ
  inside : ∀ x ∈ A, ‖x‖ ≤ L * R ∧ |x a - c * R| ≤ δ * R
  outside : ∀ t, ∀ x ∈ B t, ‖x‖ ≤ L * R ∧ 2 * δ * R ≤ sgn t * (x a - c * R)

/-- The observable moved by `v`. -/
def moved (F : SpinConfiguration N → ℂ) (v : Site) (σ : SpinConfiguration N) : ℂ :=
  F (σ ∘ (v + ·))

/-- Bounds of the reflected squares of the products, for all shifts at most `Λ * R` such
that the moved sites are at distance `κ * R` from the plane and from each other. -/
structure Checked (ν : ProbabilityMeasure (SpinConfiguration N)) (κ Λ : ℝ) (R : ℕ)
    (A : Finset Site) (O : SpinConfiguration N → ℂ) (B : Bool → Finset Site)
    (X : Bool → SpinConfiguration N → ℂ) (M : ℝ) : Prop where
  inner : ∀ (m : Normal) (k : ℤ) (t : Bool) (v : Site) (e : ℝ), (e = 1 ∨ e = -1) →
    |(k:ℝ)| ≤ Λ * R → ‖v‖ ≤ Λ * R → (∀ x ∈ A, e * m.ht x + κ * R ≤ e * k) →
    (∀ x ∈ B t, e * m.ht (v + x) + κ * R ≤ e * k) →
    (∀ x ∈ B t, ∀ y ∈ A, κ * R ≤ dist (v + x) y) →
      echo ν m k (fun σ => O σ * moved (X t) v σ) ≤ M
  outer : ∀ (m : Normal) (k : ℤ) (t : Bool) (v : Site) (e : ℝ), (e = 1 ∨ e = -1) →
    |(k:ℝ)| ≤ Λ * R → ‖v‖ ≤ Λ * R → (∀ x ∈ B t, e * m.ht (v + x) + κ * R ≤ e * k) →
      echo ν m k (moved (X t) v) ≤ M
  both : ∀ (m : Normal) (k : ℤ) (u v : Site) (e : ℝ), (e = 1 ∨ e = -1) →
    |(k:ℝ)| ≤ Λ * R → ‖u‖ ≤ Λ * R → ‖v‖ ≤ Λ * R →
    (∀ x ∈ B false, e * m.ht (u + x) + κ * R ≤ e * k) →
    (∀ x ∈ B true, e * m.ht (v + x) + κ * R ≤ e * k) →
    (∀ x ∈ B false, ∀ y ∈ B true, κ * R ≤ dist (u + x) (v + y)) →
      echo ν m k (fun σ => moved (X false) u σ * moved (X true) v σ) ≤ M

/-- The mean of the product, the side `t` moved by `v` and the other one by `u`. -/
def joint (ν : ProbabilityMeasure (SpinConfiguration N)) (O : SpinConfiguration N → ℂ)
    (X : Bool → SpinConfiguration N → ℂ) (t : Bool) (v u : Site) : ℝ :=
  (∫ σ, O σ * moved (X (!t)) u σ * moved (X t) v σ ∂ν.toMeasure).re

theorem joint_swap (t : Bool) (u v : Site) : joint ν O X t v u = joint ν O X (!t) u v := by
  simp only [joint,Bool.not_not]
  congr 2
  funext σ
  ring

theorem continuous_moved {F : SpinConfiguration N → ℂ} (hF : Continuous F) (v : Site) :
    Continuous (moved F v) := hF.comp (continuous_move v)

theorem moved_congr {F : SpinConfiguration N → ℂ} {D : Finset Site}
    (hF : ∀ σ τ, Set.EqOn σ τ D → F σ = F τ) (v : Site) {σ τ : SpinConfiguration N}
    (h : Set.EqOn σ τ ((v + ·) '' D)) : moved F v σ = moved F v τ :=
  hF _ _ fun x hx => h ⟨x,hx,rfl⟩

theorem sgn_abs (t : Bool) (z : ℝ) : |((sgn t : ℤ) : ℝ) * z| = |z| := by
  rcases sgn_mem t with h | h <;> simp [h]

theorem coord_le (x : Site) (l : Fin 3) : |(x l : ℝ)| ≤ ‖x‖ := by
  have := norm_le_pi_norm x l
  rwa [Int.norm_eq_abs] at this

namespace Scene

variable (h : Scene κ δ L c R w A O B X a b s)
include h

theorem radius_pos : (1:ℝ) ≤ R := by
  have h1 := h.size
  have h2 : (0:ℝ) < R := pos_of_mul_pos_right (by linarith) h.pos.le
  have h3 : 0 < R := by exact_mod_cast h2
  exact_mod_cast h3

omit h in
theorem go_a (t : Bool) (p q : ℤ) (x : Site) : (((go a b s w t p q + x) a : ℤ) : ℝ) =
    sgn t * ((p + q) * w) + x a := by
  simp [go]

theorem go_b (t : Bool) (p q : ℤ) (x : Site) : (((go a b s w t p q + x) b : ℤ) : ℝ) =
    s * (q * w) + x b := by
  simp [go,h.ne.symm]

theorem norm_go (t : Bool) (p q : ℤ) : ‖go a b s w t p q‖ ≤ (|(p:ℝ)| + 2 * |(q:ℝ)|) * (κ * R) := by
  have hR := h.radius_pos
  have hw : (w:ℝ) ≤ κ * R := h.upper.trans (by linarith [h.size])
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
  have h1 := abs_nonneg (p:ℝ)
  have h2 := abs_nonneg (q:ℝ)
  have h3 : 0 ≤ κ * R := hw0.trans hw
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
  rw [Int.norm_eq_abs]
  unfold go
  split_ifs
  · push_cast
    rw [sgn_abs,abs_mul,Nat.abs_cast]
    refine mul_le_mul ((abs_add_le _ _).trans (by linarith)) hw hw0 (by positivity)
  · have hs : |(s:ℝ)| = 1 := by rcases h.sign with hs | hs <;> simp [hs]
    push_cast
    rw [abs_mul,hs,one_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul (by linarith) hw hw0 (by positivity)
  · simpa using by positivity

/-- The outer observables stay away from the slab. -/
theorem far (t : Bool) {p q : ℤ} (hp : -1 ≤ p + q) {x y : Site} (hx : x ∈ B t) (hy : y ∈ A) :
    κ / 8 * R ≤ dist (go a b s w t p q + x) y := by
  have h1 := (h.outside t x hx).2
  have h2 := (h.inside y hy).2
  have h3 := QFTInfra.LatticeMaximalCorrelation.coord_le_dist (go a b s w t p q + x) y a
  rw [go_a] at h3
  have hR := h.radius_pos
  have h4 : (-1:ℝ) ≤ p + q := by exact_mod_cast hp
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
  have h5 : κ * R ≤ δ * R := mul_le_mul_of_nonneg_right h.le (by linarith)
  have h6 := h.upper
  have h7 := h.size
  have h8 : -(w:ℝ) ≤ (p + q) * w := by nlinarith
  rw [abs_le] at h2 h3
  rcases sgn_mem t with ht | ht <;> rw [ht] at h1 h3 <;> linarith [h2.1,h2.2,h3.1,h3.2]

/-- The two outer observables stay away from each other. -/
theorem apart {p q p' q' : ℤ} (hp : 0 ≤ p + q) (hp' : 0 ≤ p' + q') {x y : Site}
    (hx : x ∈ B false) (hy : y ∈ B true) :
    κ / 8 * R ≤ dist (go a b s w false p' q' + x) (go a b s w true p q + y) := by
  have h1 := (h.outside false x hx).2
  have h2 := (h.outside true y hy).2
  have h3 := QFTInfra.LatticeMaximalCorrelation.coord_le_dist
    (go a b s w false p' q' + x) (go a b s w true p q + y) a
  rw [go_a,go_a] at h3
  have hR := h.radius_pos
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
  have h4 : (0:ℝ) ≤ (p + q) * w := mul_nonneg (by exact_mod_cast hp) hw0
  have h5 : (0:ℝ) ≤ (p' + q') * w := mul_nonneg (by exact_mod_cast hp') hw0
  have h6 : κ * R ≤ δ * R := mul_le_mul_of_nonneg_right h.le (by linarith)
  have h7 := h.size
  rw [abs_le] at h3
  simp only [sgn,Bool.false_eq_true,ite_false,ite_true,Int.cast_neg,Int.cast_one] at h1 h2 h3
  linarith [h3.1]

end Scene

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
