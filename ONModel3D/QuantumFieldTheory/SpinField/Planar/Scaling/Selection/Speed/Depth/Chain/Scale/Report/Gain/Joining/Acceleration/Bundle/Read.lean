module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Sector

/-! A single reading map for all support sizes. The empty
support is unused and assigned zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

def atOne (F : Frame κ) (u r : ℝ) (x : Site) (h : X = {x}) :
    Activity F u r →L[ℝ] Space F u r X :=
  h.symm ▸ singleton F u r x

theorem atOne_eq (x y : Site) (h : ({x} : Finset Site) = {y}) :
    atOne F u r y h = singleton F u r x := by
  obtain rfl := Finset.singleton_injective h
  rfl

def view (F : Frame κ) (u r A : ℝ) (X : Finset Site) :
    Activity F u r →L[ℝ] Space F u r X :=
  if h : 2 ≤ X.card then higher F u r A ⟨X,h⟩
  else if hx : X.card = 1 then
    atOne F u r (Finset.card_eq_one.mp hx).choose (Finset.card_eq_one.mp hx).choose_spec
  else 0

theorem view_singleton (x : Site) : view F u r A {x} = singleton F u r x := by
  unfold view
  rw [dite_eq_right (by simp),dite_eq_left (Finset.card_singleton x)]
  exact atOne_eq _ _ _

theorem view_higher (x : SupportIndex) : view F u r A x.val = higher F u r A x := by
  rw [view,dite_eq_left x.property]

theorem view_norm (hA : 0 < A) (X : Finset Site) :
    ‖view F u r A X‖ ≤ (weight A X)⁻¹ := by
  have hw := (inv_pos.mpr (weight_pos hA X)).le
  by_cases hx : 2 ≤ X.card
  · rw [view,dite_eq_left hx]
    exact ContinuousLinearMap.opNorm_le_bound _ hw (higher_norm hA ⟨X,hx⟩)
  by_cases he : X.card = 1
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp he
    rw [view_singleton,weight_single,inv_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]
      exact singleton_norm _ _
  rw [view,dite_eq_right hx,dite_eq_right he,norm_zero]
  exact hw

theorem view_bound (hA : 0 < A) (X : Finset Site) (x : Activity F u r) :
    weight A X * ‖view F u r A X x‖ ≤ ‖x‖ := by
  rw [← le_inv_mul_iff₀ (weight_pos hA X)]
  exact (view F u r A X).le_of_opNorm_le (view_norm hA X) x


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
