module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray.Orient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Smoothed shifts in each orientation satisfy Lipschitz and
high-difference bounds uniformly along the varying rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Recovery.Plane.Cone.Ray (stride stride_eventually Far descend count_limit)

variable (τ : ℕ → Band)
    (U : Ultrafilter ℕ) (i : Fin 2) (s : Bool)

abbrev Ambient (τ : ℕ → Band) (U : Ultrafilter ℕ) :=
  Light.Ultra.Space U (family τ)

def move (p : ℕ → ℕ) : Ambient τ U →L[ℂ] Ambient τ U :=
  raiseTo (F := family τ) U (fun n => turn (τ n) i s) (fun n => turn_norm (τ n) i s) p

def smooth (l : ℕ → ℕ) : Ambient τ U →L[ℂ] Ambient τ U :=
  raiseTo (F := family τ) U (fun n => step (τ n)) (fun n => step_norm (τ n)) l

theorem move_zero : move τ U i s 0 = 1 := raiseTo_zero U _ _

theorem move_norm (p : ℕ → ℕ) : ‖move τ U i s p‖ ≤ 1 := raiseTo_norm U _ _ p

theorem move_smooth (p l : ℕ → ℕ) :
    Commute (move τ U i s p) (smooth τ U l) :=
  raiseTo_commute U _ _ _ _ p l (fun n => turn_step (τ n) i s)

theorem move_steps (k p : ℕ → ℕ) (a : ℕ) :
    move τ U i s (a • k+p) = (move τ U i s k)^a * move τ U i s p := by
  unfold move
  rw [raiseTo_add,raiseTo_mul]

variable {l : ℕ → ℕ} (hl : Tendsto l U atTop)
include hl

theorem difference (m : ℕ) (hm : 0 < m) :
    ‖(1-move τ U i s (stride m l))^m * smooth τ U l‖ ≤ (1/8:ℝ)^m := by
  apply raiseTo_difference U _ _ _ _ _ _ _ (by positivity)
  filter_upwards [stride_eventually hl hm] with n hn
  exact turn_high (τ n) i s _ _ _ hn.1 hn.2.1

theorem smooth_error (x : Ambient τ U) (m : ℕ) (hm : 0 < m) (p : ℕ → ℕ) :
    ‖((1-move τ U i s (stride m l))^m) (move τ U i s p (smooth τ U l x))‖ ≤
      (1/8:ℝ)^m * ‖x‖ := by
  have he : move τ U i s p (smooth τ U l x) =
      smooth τ U l (move τ U i s p x) := by
    exact congrArg (fun A : Ambient τ U →L[ℂ] Ambient τ U => A x)
      (move_smooth τ U i s p l).eq
  rw [he]
  exact (((1-move τ U i s (stride m l))^m * smooth τ U l).le_of_opNorm_le
    (difference τ U i s hl m hm) _).trans
    (mul_le_mul_of_nonneg_left
      (((move τ U i s p).le_of_opNorm_le (move_norm τ U i s p) x).trans_eq (one_mul _))
      (by positivity))

theorem vanish (x : Ambient τ U) {K : ℝ} (hk : 0 ≤ K) {f : Ambient τ U → ℂ}
    (hf : ∀ y z, f (y+z) = f y + f z) (hbound : ∀ y, ‖f y‖ ≤ K * ‖y‖)
    (N : ℕ) (hz : ∀ p, Far U l N p → f (move τ U i s p (smooth τ U l x)) = 0) :
    f (smooth τ U l x) = 0 :=
  descend hl (move_norm τ U i s) (move_steps τ U i s)
    (smooth_error τ U i s hl x) hk hf hbound (move_zero τ U i s) N hz

omit hl in
theorem move_lipschitz (i : Fin 2) (b : Bool) {U : Ultrafilter ℕ} {t : ℕ → ℝ}
    (ht : Tendsto t U atTop) {s C : ℝ} (hs : 0 < s) (hc : 0 ≤ C)
    {p : ℕ → ℕ} (hp : ∀ᶠ n in U, (p n:ℝ) ≤ C * Real.exp (t n)) :
    ‖(1-move τ U i b p) * smooth τ U (Light.Plane.count t s)‖ ≤ 262144 * C / s := by
  let l := Light.Plane.count t s
  have hrows : ∀ᶠ n in U, ‖(1-(turn (τ n) i b)^(p n))^1 * (step (τ n))^(l n)‖ ≤
      262144 * C / s := by
    filter_upwards [hp,(count_limit ht hs).eventually_ge_atTop 8] with n hn hl
    change 8 ≤ l n at hl
    have hpos : (0:ℝ) < l n := by exact_mod_cast (show 0 < l n by omega)
    have h₁ : (1:ℝ) ≤ l n := by exact_mod_cast (show 1 ≤ l n by omega)
    have hf : Real.exp (t n) / 2 * s < (l n:ℝ) + 1 := Nat.lt_floor_add_one _
    have hlower : Real.exp (t n) * s / 4 ≤ (l n:ℝ) := by linarith only [hf,h₁]
    rw [pow_one]
    refine (move_bound (τ n) i b (p n) (l n) hl).trans ?_
    apply (div_le_div_iff₀ hpos hs).mpr
    have hps := mul_le_mul_of_nonneg_right hn hs.le
    have hCs := mul_le_mul_of_nonneg_left hlower hc
    nlinarith only [hps,hCs]
  have h := raiseTo_difference (F := family τ) U (fun n => turn (τ n) i b) (fun n => turn_norm (τ n) i b)
    (fun n => step (τ n)) (fun n => step_norm (τ n)) p l 1 (by positivity) hrows
  simpa only [pow_one,move,smooth,l] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray
end
