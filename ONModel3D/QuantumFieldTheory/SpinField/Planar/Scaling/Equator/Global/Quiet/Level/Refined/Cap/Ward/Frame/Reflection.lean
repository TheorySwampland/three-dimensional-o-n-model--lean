module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Plane
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A reflection on a sphere orthogonal to the unit disk is a
recentered Kelvin transform. Its homogeneous matrix is used for
both spatial directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ R b : ℝ}
open Pose (near)
open Planar.Recovery.Plane.Footprint (planeLift)
variable {w z : ℂ}

def mark (i : Fin 3) (a : ℝ) : ℂ := if i = 1 then (a:ℂ) else a • Complex.I

theorem mark_lift (hi : i ≠ 0) (a : ℝ) :
    planeLift (mark i a) = a • axis i := by
  ext j
  fin_cases i
  · exact (hi rfl).elim
  · fin_cases j <;> simp [mark,planeLift,component]
  fin_cases j <;> simp [mark,planeLift,component]

theorem mark_sq (i : Fin 3) (a : ℝ) : ‖mark i a‖^2 = a^2 := by
  unfold mark
  split <;> simp

theorem Maps.reverse {A B : Coord → Coord} (h : Maps Δ f g A)
    (he : ∀ z, B (A z) = z) : Maps Δ g f B := by
  constructor
  · intro z w hz
    obtain ⟨y,hy,rfl⟩ := h.onto _ _ hz
    rwa [he]
  exact fun z w hz => ⟨_,h.forward _ _ hz,he z⟩

theorem mark_center (d : Scalar.Law Q c Δ) (hi : i ≠ 0) (a : ℝ) (hr : 0 < r)
    (f : Test Q c) :
    Maps Δ f (near d (mark i a) hr f) (localize i a r) := by
  refine localized hr ?_
  rw [← mark_lift hi]
  exact near_value d _ _ f

theorem mark_circle (d : Scalar.Law Q c Δ) (hi : i ≠ 0) (a : ℝ) (hr : 0 < r)
    (f : Test Q c) :
    Maps Δ f (f.circle d (mark i a) hr) (place i a r ∘ (invert ∘ localize i a r)) := by
  have h := (mark_center d hi a hr f).then_move (inverted d _)
  rw [← Port.centre_near] at h
  exact h.then_move ((mark_center d hi a hr _).reverse (place_cancel hr i a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
