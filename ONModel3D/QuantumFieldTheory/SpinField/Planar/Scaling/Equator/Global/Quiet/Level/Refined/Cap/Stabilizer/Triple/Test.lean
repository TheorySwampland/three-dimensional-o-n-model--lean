module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Triple.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Circle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pullback of a real test by the composite is exact, including its density to the power three minus the dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple

open Set Metric Critical Critical.Interaction
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Disk (factor turn)
open Stress.Geometry (interaction_radius radius_sq)

variable {p q w z : ℂ} {r b a : ℝ} {x : Point 2}

open Scalar (Test)
open Real (mul_rpow)

variable {Q : FieldLaw 2} {c Δ : ℝ} {d : Scalar.Law Q c Δ}

theorem test_eq {j k : Test Q c} (h : ∀ x ∈ future, j.f x = k.f x) : j = k := by
  have he : j.f = k.f := by
    apply SchwartzMap.ext
    intro x
    by_cases hx : x ∈ future
    · exact h x hx
    have hu (t : Test Q c) : t.f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (t.upper x h))
    rw [hu,hu]
  cases j
  cases k
  cases he
  rfl

theorem evaluate (j : Test Q c) (d : Scalar.Law Q c Δ) (p : ℂ) (hr : 0 < r) (x : Point 2) :
    (j.circle d p hr).f x = factor p r x ^ (3-Δ) * j.f (Disk.turn p r x) :=
  Disk.circleTest_apply Δ p hr j.inside x

theorem triple (d : Scalar.Law Q c Δ) (j : Test Q c)
    (hr : 0 < r) (hb : 0 < b) (hL : b^2 < ‖q-p‖^2)
    (ha : a*(‖q-p‖^2-b^2) = r^2) (hp : 0 < a) :
    ((j.circle d p hr).circle d q hb).circle d p hr =
      j.circle d (p+a • (q-p)) (mul_pos hp hb) := by
  apply test_eq
  intro x hx
  have hy := Disk.turn_future p hr hx
  have hz := Disk.turn_future q hb hy
  have hf := (Disk.factor_pos p hr hx).le
  have hg := (Disk.factor_pos q hb hy).le
  have hh := (Disk.factor_pos p hr hz).le
  obtain ⟨h₁,h₂⟩ := conjugate hr hb hx hL ha
  rw [evaluate,evaluate,evaluate,evaluate,← h₁,h₂,mul_rpow (mul_nonneg hh hg) hf,mul_rpow hh hg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple
end
