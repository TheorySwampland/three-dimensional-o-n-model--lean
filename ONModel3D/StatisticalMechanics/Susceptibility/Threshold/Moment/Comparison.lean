module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Control
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Norm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Grid

/-! Wall moments at the original coupling in a common free reference
volume or in the infinite free state. The reference of each translated
wall is centred at its own translate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment

open QuantumFieldTheory.SpinField Planar Planar.Scaling Planar.Scaling.Thermal
open Thermal.Heated.Rigid.Truncate (high)
open Detect (freeCube)
open PhaseDiagram MeasureTheory Critical
open Stress.Fixed.Construction.Displacement (add_mem origin_mem)
open Equator.Window.Ramp.Budget.Trial.Relay.Collar (Dominates)
open Synchronous (Reading E)
open Determinant (predict)
open Direction (Law moment)
open Line (moveBy)
open Reverse (moment_pow moment_mono high_eq)
open scoped ENNReal

variable {β C : ℝ} {n r R p : ℕ} {μ : Law} {X : Reading} {a : Site} {Λ : Finset Site}

theorem moved_moment (hC : 1 ≤ C)
    (hd : Dominates μ (XY.freeLaw β (move a (box (4*r)))) (move a (box r)) C)
    (hp : 1 ≤ p) (hX : DependsOn X (box r : Set Site)) :
    moment μ p (moveBy a X) ≤ C * moment (freeCube β r) p X := by
  have he : DependsOn (moveBy a X) (move a (box r) : Set Site) :=
    Stress.Fixed.shift_dependsOn hX a
  have hb := hd (fun σ => |moveBy a X σ|^p) ((moveBy a X).continuous.abs.pow p)
    (fun _ => by positivity) (fun _ _ hh => congrArg (fun z : ℝ => |z|^p) (he hh))
  have hp' : 0 < p := hp
  apply le_of_pow_le_pow_left₀ hp'.ne' (mul_nonneg (zero_le_one.trans hC) (show 0 ≤ moment (freeCube β r) p X from ENNReal.toReal_nonneg))
  rw [mul_pow, moment_pow _ _ hp', moment_pow _ _ hp']
  rw [integral_move] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC hp'.ne')
    (integral_nonneg fun _ => by positivity))

theorem move_predict (β : ℝ) (V : Finset Site) (a : Site) (X : Reading) :
    moveBy a (predict β V X) = predict β (move a V) (moveBy a X) :=
  ContinuousMap.ext fun σ => congrFun (Detect.gibbsAverage_shift (β := β) X.continuous.measurable
    a V) σ

private theorem move_subset (hr : r ≤ R) (ha : a ∈ box (R-r)) :
    move a (box (4*r)) ⊆ box (4*R) := by
  intro y hy
  have hm : y - a ∈ box (4*r) := (mem_move a _).mp (by simpa using hy)
  simpa only [sub_add_cancel] using Cut.box_subset (show 4*r+(R-r) ≤ 4*R by omega) (add_mem hm ha)

private theorem local_predict (β : ℝ) (hr : 1 ≤ r) (hX : DependsOn X (box r : Set Site)) :
    DependsOn (predict β (box (r-1)) X) (box r : Set Site) :=
  (Detect.wall_dependsOn (β := β) hr X.continuous.measurable hX).mono
    (Finset.coe_subset.mpr Finset.sdiff_subset)

namespace Control

variable (h : Control β n C)
include h

theorem local_finite (hn : n ≤ r) (hp : 1 ≤ p) (hX : DependsOn X (box r : Set Site))
    (hΛ : move a (box (4*r)) ⊆ Λ) :
    moment (XY.freeLaw β Λ) p (moveBy a X) ≤ C * moment (freeCube β r) p X :=
  moved_moment h.cost (h.finite hn hΛ) hp hX

theorem local_infinite (a : Site) (hn : n ≤ r) (hp : 1 ≤ p) (hX : DependsOn X (box r : Set Site)) :
    moment (XY.freeState β) p (moveBy a X) ≤ C * moment (freeCube β r) p X :=
  moved_moment h.cost (h.full a hn) hp hX

theorem cube (hn : n ≤ r) (hp : 1 ≤ p) (hX : DependsOn X (box r : Set Site)) (hr : r ≤ R) :
    moment (freeCube β R) p X ≤ C * moment (freeCube β r) p X := by
  have hh := h.local_finite hn hp hX (move_subset hr (origin_mem _))
  rwa [Line.moveBy_zero,← freeCube_eq] at hh

theorem predict_finite (hn : n ≤ r) (hp : 1 ≤ p) (hX : DependsOn X (box r : Set Site))
    (hΛ : move a (box (4*r)) ⊆ Λ) :
    moment (XY.freeLaw β Λ) p (predict β (move a (box (r-1))) (moveBy a X)) ≤ C * high β p X r := by
  rw [← move_predict,high_eq _ _ _ hp]
  exact h.local_finite hn hp (local_predict β (h.start.trans hn) hX) hΛ

theorem predict_infinite (a : Site) (hn : n ≤ r) (hp : 1 ≤ p) (hX : DependsOn X (box r : Set Site)) :
    moment (XY.freeState β) p (predict β (move a (box (r-1))) (moveBy a X)) ≤ C * high β p X r := by
  rw [← move_predict,high_eq _ _ _ hp]
  exact h.local_infinite a hn hp (local_predict β (h.start.trans hn) hX)

theorem predict_cube (hn : n ≤ r) (hp : 1 ≤ p) (hX : DependsOn X (box r : Set Site))
    (hr : r ≤ R) (ha : a ∈ box (R-r)) :
    moment (freeCube β R) p (moveBy a (predict β (box (r-1)) X)) ≤ C * high β p X r := by
  rw [freeCube_eq,move_predict]
  exact h.predict_finite hn hp hX (move_subset hr ha)

theorem expect (hn : n ≤ r) (hp : 1 ≤ p) (hX : DependsOn X (box r : Set Site)) :
    |E (XY.freeState β) X| ≤ C * moment (freeCube β r) p X := by
  have hc := h.local_infinite 0 hn hp hX
  rw [Line.moveBy_zero] at hc
  refine le_trans ?_ ((moment_mono _ _ (show ((1:ℕ):ℝ≥0∞) ≤ p by exact_mod_cast hp)).trans hc)
  have he := moment_pow (XY.freeState β) X (by decide : 0 < 1)
  rw [pow_one] at he
  simp_rw [pow_one] at he
  rw [he]
  exact abs_integral_le_integral_abs

end Control
end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment
