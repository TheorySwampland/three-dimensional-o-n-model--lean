module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Fee
import Mathlib.Tactic.Ring

/-! Recover the joint posterior from its action on bounded coarse
tests. Phase averaging takes place outside the posterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical RealInnerProductSpace

namespace Projection

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {p : Letters A} {a c C ε η d D : ℝ} {L R n : ℕ} {i : Site}

open UniqueCFT.Report (Law)
open Trial (Joint)

variable {Ω Θ U : Type} [Fintype Ω] [Fintype Θ] {R' : ℕ}
    {J : Joint Ω Θ U A R' R}

private theorem fiber (J : Joint Ω Θ U A R' R) (hp : ∀ S y, 0 < entries p S y)
    (f : Word A (8*R) → ℝ) (F : Ω → ℝ) :
    ∑ y, entries p (box (8*R)) y * (f y * J.posterior p y F) =
      J.Q.mean (fun ω => f (J.Y ω) * F ω) := by
  unfold Law.mean
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := J.Y) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  rw [Joint.posterior,mul_left_comm,mul_div_cancel₀ _ (hp _ _).ne',mul_sum]
  refine sum_congr rfl fun ω hω => ?_
  change f y * (J.Q.mass ω * F ω) = J.Q.mass ω * (f (J.Y ω) * F ω)
  rw [(mem_filter.mp hω).2,mul_left_comm]

theorem reading (J : Joint Ω Θ U A R' R) (hp : ∀ S y, 0 < entries p S y)
    (f : Word A (8*R) → ℝ) (i : Site) :
    (∑ y, entries p (box (8*R)) y * (f y *
      J.θ.mean (fun t => J.posterior p y (J.A t i)))) =
      J.θ.mean (fun t => J.Q.mean (fun ω => f (J.Y ω) * J.A t i ω)) := by
  change _ = ∑ t, J.θ.mass t * J.Q.mean (fun ω => f (J.Y ω) * J.A t i ω)
  simp_rw [← fiber J hp f]
  unfold Law.mean
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun y _ => by ring

theorem difference (J : Joint Ω Θ U A R' R) (hp : ∀ S y, 0 < entries p S y)
    (f : Word A (8*R) → ℝ) (i : Site) (a : ℝ) :
    (∑ y, entries p (box (8*R)) y * (f y *
      (J.θ.mean (fun t => J.posterior p y (J.A t i)) - a))) =
      J.θ.mean (fun t => J.Q.mean (fun ω => f (J.Y ω) * J.A t i ω)) -
        a * (∑ y, entries p (box (8*R)) y * f y) := by
  simp only [mul_sub,sum_sub_distrib]
  rw [reading J hp,mul_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun y _ => by ring)

end Projection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
