module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ride
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Force
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Equation
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The marked mean of a source before the conditional covariance is subtracted. In
infinite volume it solves the equation of the paths whose loss is the given
source, and in a finite box it lies below this equation, since the force in the
box is larger, continuity/scalar-variance/potential.md section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter
open Color hiding climb rise
open Mark (Axes)
open Directional (adjacent)
open scoped InnerProductSpace Classical Topology

variable {N : ℕ+} {β R : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N} {Λ Q : Finset Site}
  {g : Site → ℝ} {a : Site → ℝ}

/-- The marked mean divided by the mean sign, in infinite volume. -/
def whole (β R : ℝ) (Q : Finset Site) (g : Site → ℝ) (a : Site → ℝ) (x : Site) : ℝ :=
  (∑ y ∈ Q, kernel β 0 a x y * g y) / (R ^ 2 * height β 0 a x)

/-- The marked mean of a box divided by the mean sign of the infinite volume. -/
def boxed (β R : ℝ) (Λ Q : Finset Site) (g : Site → ℝ) (a : Site → ℝ) (x : Site) : ℝ :=
  (∑ y ∈ Q, boxKernel β 0 Λ a x y * g y) / (R ^ 2 * height β 0 a x)

/-- The loss of the marked mean. -/
def label (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  amplitude E.q η x * (if x ∈ Q then g x else 0) / (R ^ 2 * magnet β 0 (amplitude E.p η) x)

/-- The derivative of a quotient by the mean sign along the rotation of one spin. -/
theorem hasDerivAt_quotient (hβ : 0 ≤ β) (h : η ∈ inner β E) (hR : R ≠ 0)
    {Ψ : (Site → ℝ) → ℝ} {w : ℝ → ℝ} {U : Site → ℝ} {γ F : ℝ}
    (hΨ : ∀ t, 0 < t → Ψ (update (amplitude E.p η) x t) =
      w t / (R ^ 2 * magnet β 0 (update (amplitude E.p η) x t) x))
    (hw : HasDerivAt w (γ + β * ∑ k ∈ adjacent x, R ^ 2 * (height β 0 (amplitude E.p η) k * U k) -
      w (amplitude E.p η x) * F) (amplitude E.p η x))
    (hU : w (amplitude E.p η x) = R ^ 2 * (magnet β 0 (amplitude E.p η) x * U x)) :
    HasDerivAt (fun θ => Ψ (amplitude E.p (swirlAt E x θ η)))
      ((∑ y ∈ adjacent x, rate β E x y η * (U x - U y)) / speed β E x η -
        amplitude E.q η x * γ / (R ^ 2 * magnet β 0 (amplitude E.p η) x) +
          amplitude E.q η x * U x * (F - force β 0 (amplitude E.p η) x)) 0 := by
  set a := amplitude E.p η with hadef
  have ha : ∀ x, 0 ≤ a x := amplitude_nonneg' _ _
  have hx : 0 < a x := (inner_amplitude h x).1
  have hm : magnet β 0 a x ≠ 0 := (h x).2.2.1.ne'
  have hn : magnet β 0 (amplitude E.q η) x ≠ 0 := (h x).2.2.2.ne'
  have hq := (coordinate_of_covered (covered_of_inner h) x).2
  have h1 := hw.div ((hasDerivAt_magnet hβ ha 0 hx x).const_mul (R ^ 2)) (by
    simp only [update_eq_self]
    exact mul_ne_zero (pow_ne_zero 2 hR) hm)
  simp only [update_eq_self] at h1
  have h2 : (fun t => Ψ (update a x t)) =ᶠ[𝓝 (a x)]
      (w / fun t => R ^ 2 * magnet β 0 (update a x t) x) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact hΨ t ht
  have h3 := hasDerivAt_first (Φ := Ψ) (h x).1 (h1.congr_of_eventuallyEq h2)
  refine h3.congr_deriv ?_
  have h4 : ∑ y ∈ adjacent x, rate β E x y η * (U x - U y) =
      magnet β 0 (amplitude E.q η) x * amplitude E.q η x * (β * ((∑ y ∈ adjacent x,
        height β 0 a y) * U x) - β * ∑ y ∈ adjacent x, height β 0 a y * U y) := by
    rw [Finset.sum_mul, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [rate, ite_eq_left hy, height, ← hadef]
    ring
  rw [hU, response_self, hq, h4, speed, ← hadef, ← Finset.mul_sum]
  field_simp
  ring

theorem sum_mul_eq {κ : Site → ℝ} (hR : R ≠ 0) {k : Site} (hk : 0 < height β 0 a k) :
    ∑ y ∈ Q, κ y * g y =
      R ^ 2 * (height β 0 a k * ((∑ y ∈ Q, κ y * g y) / (R ^ 2 * height β 0 a k))) := by
  have h := hk.ne'
  field_simp

theorem height_pos_of_inner (h : η ∈ inner β E) (k : Site) : 0 < height β 0 (amplitude E.p η) k :=
  mul_pos (inner_amplitude h k).1 (h k).2.2.1

/-- The marked mean solves the equation of the paths. -/
theorem solves_whole (hβ : 0 ≤ β) (hR : R ≠ 0) (Q : Finset Site) (g : Site → ℝ) (x : Site) :
    Solves β E (fun y η => whole β R Q g (amplitude E.p η) y) (label β R E Q g) x := by
  intro η h
  have ha : ∀ x, 0 ≤ amplitude E.p η x := amplitude_nonneg' _ _
  have hx := (inner_amplitude h x).1
  let w (t : ℝ) := ∑ y ∈ Q, kernel β 0 (update (amplitude E.p η) x t) x y / t * g y
  have hw0 : w (amplitude E.p η x) =
      (∑ y ∈ Q, kernel β 0 (amplitude E.p η) x y * g y) / amplitude E.p η x := by
    simp only [w, update_eq_self, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hw := HasDerivAt.fun_sum fun y (_ : y ∈ Q) =>
    (hasDerivAt_rise hβ le_rfl ha hx y).mul_const (g y)
  have h1 := hasDerivAt_quotient (Ψ := fun a => whole β R Q g a x) (w := w)
    (U := whole β R Q g (amplitude E.p η)) (γ := if x ∈ Q then g x else 0)
    (F := force β 0 (amplitude E.p η) x) hβ h hR (fun t ht => ?_) (hw.congr_deriv ?_) ?_
  · refine h1.congr_deriv ?_
    rw [drift, label, sub_self, mul_zero, add_zero]
  · simp only [whole, w, height, update_self]
    rw [Finset.sum_congr rfl fun y _ => (by ring :
      kernel β 0 (update (amplitude E.p η) x t) x y / t * g y =
        kernel β 0 (update (amplitude E.p η) x t) x y * g y / t), ← Finset.sum_div, div_div]
    exact congrArg _ (by ring)
  · have e1 (k : Site) : R ^ 2 * (height β 0 (amplitude E.p η) k *
        whole β R Q g (amplitude E.p η) k) = ∑ y ∈ Q, kernel β 0 (amplitude E.p η) k y * g y :=
      (sum_mul_eq hR (height_pos_of_inner h k)).symm
    simp only [e1, hw0]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq]
    refine congrArg₂ (· - ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun y _ => ?_))
      (Finset.sum_congr rfl fun y _ => by ring)
    rw [mul_assoc, Finset.sum_mul]
  · rw [hw0, sum_mul_eq (g := g) (Q := Q) (κ := fun y => kernel β 0 (amplitude E.p η) x y) hR
      (height_pos_of_inner h x), height, whole, height]
    field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
