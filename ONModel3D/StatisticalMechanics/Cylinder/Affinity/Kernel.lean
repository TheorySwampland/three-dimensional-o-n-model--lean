module

public import ONModel3D.StatisticalMechanics.Cylinder.Facing.Equivariance
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width

/-! The opposite-layer amplitude has unit norm before and after fixing the first direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity

open MeasureTheory Facing Stationary Filter
open Vacuum (turn)
open Copy (combined)
open Direction (north layerMean)
open Cylinder.Frame (normal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal ComplexConjugate Topology

variable {N L d : ℕ+} {β ρ : ℝ} {m r : ℕ}

/-- The time between opposite slices of an even cylinder of aspect ratio r. -/
def half (L : ℕ+) (r : ℕ) := r * L.val / 2

theorem twice (hL : Even L.val) (r : ℕ) : 2 * half L r = r * L.val :=
  Nat.mul_div_cancel' (dvd_mul_of_dvd_right hL.two_dvd r)

theorem half_pos (hL : Even L.val) (hr : 0 < r) : 0 < half L r := by
  have he := twice hL r
  have hp := Nat.mul_pos hr L.pos
  omega

/-- The half-time transition kernel normalized in the stationary product measure. -/
def U (N L : ℕ+) (β : ℝ) (r : ℕ) : C(Layer N L × Layer N L, ℝ) :=
  ⟨fun p => P N L β (half L r) p.1 p.2 / Real.sqrt (Shape.theta N L β r),
    (continuous_P N L β _).div_const _⟩

theorem U_apply (β : ℝ) (r : ℕ) (s t : Layer N L) : U N L β r (s,t) =
    P N L β (half L r) s t / Real.sqrt (Shape.theta N L β r) := rfl

theorem U_turn (β : ℝ) (r : ℕ) (g : GroupO N) (s t : Layer N L) :
    U N L β r (turn L g s,turn L g t) = U N L β r (s,t) := by
  rw [U_apply, P_turn, U_apply]

theorem U_pos (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r)
    (p : Layer N L × Layer N L) : 0 < U N L β r p :=
  div_pos (P_pos _ _ _ _) (Real.sqrt_pos.mpr (Shape.theta_pos N hβ hL hr))

theorem norm_independent (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) :
    ∫ z, U N L β r z ^ 2 ∂independent N L β = 1 := by
  have hθ := Shape.theta_pos N hβ hL hr
  have he : (∫ z, P N L β (half L r) z.1 z.2 ^ 2 ∂independent N L β) =
      Shape.theta N L β r := by
    rw [independent, ← theta_square N L hβ (half_pos hL hr), twice hL, Shape.theta]
  change ∫ z, (P N L β (half L r) z.1 z.2 / Real.sqrt (Shape.theta N L β r)) ^ 2
    ∂independent N L β = 1
  simp_rw [div_pow, Real.sq_sqrt hθ.le]
  rw [integral_div, he, div_self hθ.ne']

theorem norm_facing (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) :
    ∫ z, U N L β r z ^ 2 ∂Facing.reference N L β = 1 := by
  rw [Facing.average (F := fun z => U N L β r z ^ 2) β ((U N L β r).continuous.pow 2).stronglyMeasurable
    (fun g s t => congrArg (· ^ 2) (U_turn β r g s t)), norm_independent N hβ hL hr]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity
end
