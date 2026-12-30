module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Turn
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! Two ordinary source directions at a time give the exchange
symmetry, the constant intensity derivative and the annular plane
used in the contact estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def logPlane (P : LengthPair) (z : Point 2) (a : ℝ) (v w : Point 2 → ℝ) (r : ℝ × ℝ) :=
  P (fun q => base q + a + (r.1 * v q + r.2 * w q)) 0 z

def DifferentiablePair (P : LengthPair) : Prop :=
  ∀ z ≠ 0, ∀ a, ∀ v w, SmoothTest v → SmoothTest w →
    DifferentiableAt ℝ (logPlane P z a v w) 0

def sourceSlope (P : LengthPair) (d T : ℝ) (z : Point 2) :=
  deriv (fun t => constantKernel (unitField P d) t z) T

variable {P : LengthPair} {z : Point 2} {d ρ T : ℝ}

theorem surface_eq (P : LengthPair) (hd : d ≠ 0) (hT : 0 < T)
    (z : Point 2) (v w : Point 2 → ℝ) :
    Cap.surface (unitField P d) d T z v w = logPlane P z (-(log T / d)) v w := by
  funext r
  unfold Cap.surface unitField logPlane
  rw [roundLog_exp hd hT (fun q => r.1 * v q + r.2 * w q)]
  simp only [sub_eq_add_neg]

theorem profile_eq (P : LengthPair) (hd : d ≠ 0) (hT : 0 < T)
    (z : Point 2) (v : Point 2 → ℝ) (r : ℝ) :
    Cap.profile (unitField P d) d T z v r =
      P (fun q => base q - log T / d + r * v q) 0 z := by
  unfold Cap.profile unitField
  rw [roundLog_exp hd hT (fun q => r * v q)]

theorem DifferentiablePair.surface (h : DifferentiablePair P)
    (hd : d ≠ 0) (hT : 0 < T) (hρ : 0 < ρ) (n : ℝ) (hz : z ≠ 0) :
    DifferentiableAt ℝ (Cap.surface (unitField P d) d T z (Cap.direction ρ z)
      (Cap.localized n ρ z)) 0 := by
  rw [surface_eq P hd hT]
  exact h z hz _ _ _ (SmoothTest.direction hρ z) (SmoothTest.compact (Cap.localized_smooth n hρ z)
    (Cap.localized_compact n ρ z))

theorem DifferentiablePair.reflects (h : DifferentiablePair P) (hd : d ≠ 0)
    (hs : ∀ L x y, P L x y = P L y x)
    (ht : ∀ p, Carries P (turn p) (Equator.Quiet.Sphere.factor p)) :
    Reflects (unitField P d) d := by
  refine ⟨?_, fun _ hz _ ha he _ _ => turn_exchange d hs ht hz ha he⟩
  intro T hT ρ hρ z hz
  let v := chordLog ρ 0 - chordLog ρ z
  have he : twisted (unitField P d) d T ρ z = Cap.surface (unitField P d) d T z v
      (fun _ => 1) := by
    funext r
    refine congrArg (unitField P d z) (funext fun q => ?_)
    simp only [twistSource, v, Pi.sub_apply, mul_one, add_comm r.2]
  rw [he, surface_eq P hd hT]
  exact h z hz _ _ _ ((SmoothTest.chordLog hρ 0).sub (SmoothTest.chordLog hρ z))
    (SmoothTest.const 1)

theorem DifferentiablePair.point_derivative (h : DifferentiablePair P)
    (d : ℝ) (hT : 0 < T) (hz : z ≠ 0) :
    HasDerivAt (fun t => constantKernel (unitField P d) t z) (sourceSlope P d T z) T := by
  suffices hv : DifferentiableAt ℝ (fun t => constantKernel (unitField P d) t z) T from
    hv.hasDerivAt
  let g (t : ℝ) := (log T / d - log t / d, (0 : ℝ))
  have hg : DifferentiableAt ℝ g T :=
    ((differentiableAt_const _).sub ((Real.differentiableAt_log hT.ne').div_const d)).prodMk
      (differentiableAt_const _)
  have hc : g T = 0 := by simp [g]
  have he : (fun t => constantKernel (unitField P d) t z) =
      logPlane P z (-(log T / d)) (fun _ => 1) (fun _ => 0) ∘ g := by
    funext t
    refine congrArg (fun L => P L 0 z) ?_
    funext q
    simp only [roundLog, g]
    ring
  rw [he]
  exact DifferentiableAt.comp T
    (by rw [hc]; exact h z hz _ _ _ (SmoothTest.const 1) (SmoothTest.const 0)) hg


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
