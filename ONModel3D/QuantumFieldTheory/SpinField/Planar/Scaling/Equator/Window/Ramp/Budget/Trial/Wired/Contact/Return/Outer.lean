module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Environment
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! Enlarging the pinned wall to the entire inner box can only
increase the exterior Fourier coefficient. The original field is
then a constant and cancels from the quotient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return

open MeasureTheory Filter
open StatisticalMechanics hiding field
open PhaseDiagram
open LayerBridge.Twist (pinned pinned_pos scale_pos fixAngles cut)
open FixedCenter.Large.Plane (charge charge_edge charge_site)
open Thermal.Ring.Patch (field fixed magnet)
open Thermal.Length.Weak (tilt tilt_eq tilt_continuous tilt_pos)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (S W : Finset V) {t : ℝ}

open LayerBridge.Twist (star_congr star_pos)
open LayerBridge.Twist renaming star → axisWeight
open Thermal.Length.Weak.Exterior (hard hard_eq test)
open Thermal.Ring.Patch (oneRoot)
open Current.Twist.Row.Jump (four_formula)
open NonGaussian.Bridge.Chain.Signed (environment)

variable {U : Finset V}

private theorem cancel (hS : S ⊆ U) (t : ℝ) (f : (V → Circle) → ℝ) :
    pinned U (fun z => f z * tilt g S t z) 1 =
      pinned U (fun z => f z * XY.angleWeight g.charge g.coupling 1 z) 1 *
        axisWeight S id t 1 1 := by
  rw [pinned, pinned, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [tilt_eq, mul_assoc]
  have he := star_congr S id t 1 (fixAngles U 1 z) 1 (fun i hi => ite_eq_left (hS hi))
  rw [he]

theorem external (hS : S ⊆ U) (x j : V) (hj : j ∈ U) (t : ℝ) :
    score g S U t (double x) = Pair.moment g U x := by
  have hz := cancel g S hS t (fun _ => 1)
  simp only [one_mul] at hz
  rw [score, cancel g S hS, hz, mul_div_mul_right _ _ (star_pos S id t 1 1).ne']
  have he := hard_eq g U x j
  rw [hard,show oneRoot U j = none from ite_eq_left hj] at he
  refine Eq.trans ?_ he.symm
  refine congrArg₂ (· / ·) ?_ rfl
  rw [pinned, pinned]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  have hu : fixAngles U 1 z j = 1 := ite_eq_left hj
  rw [test, hu, one_div]
  rfl

theorem outside_bound (ht : 0 ≤ t) (hS : S ⊆ U) (hw : W ⊆ U) (x j : V) (hj : j ∈ U) :
    score g S W t (double x) ≤ Pair.moment g U x :=
  (score_mono g S W ht hw _).trans_eq (external g S hS x j hj t)

theorem moment_mono {q : V → ℝ} (hu : q ≤ 1) (x : V) :
    Pair.moment (environment g q) W x ≤ Pair.moment g W x := by
  have hj (e : E) : g.weaken q e ≤ g.coupling e := by
    have hm := g.weaken_mono hu e
    rwa [NonGaussian.Bridge.Graph.weaken_one] at hm
  simp only [Pair.moment, four_formula, Pi.one_apply, Real.sqrt_one, one_mul,
    NonGaussian.Bridge.Graph.weaken_one]
  exact FixedCenter.Four.Word.fourier_mono _ (g.weaken_nonneg q) hj _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return
