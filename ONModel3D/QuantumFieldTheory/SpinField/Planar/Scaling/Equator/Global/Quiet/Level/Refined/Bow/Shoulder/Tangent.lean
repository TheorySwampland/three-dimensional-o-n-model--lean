module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Ray
import Mathlib.Tactic.Positivity

/-! Glue the two local descriptions along the common
tangent. A purely polar arc has a quadratic error against the
ordinary disk at the contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric Biarc
open Terminal (face sign profile)
open Tip (bend)
open Latitude (widths)
open Bow.Fan (Chart across)
open Bow.Contact (constant)

def Switch (e side : Bool) (θ d b l : ℝ) (p : ℝ → ℂ) (Z : ℝ → Set ℂ) :=
  ∀ r ∈ widths, ∀ x : ℂ, dist x (p r) ≤ 4*l →
    (0 ≤ sign side (across x b) → (x ∈ Z r ↔ x ∈ polar (θ,r) (r+sign e d))) ∧
    (sign side (across x b) ≤ 0 → (x ∈ Z r ↔ x ∈ cap (θ,r) d b))

variable {θ d u β w l b : ℝ} {g : Chart} {X Y Z : ℝ → Set ℂ}
    {p : ℝ → ℂ} {e side : Bool}

theorem Pin.tangent (h : Pin θ d u β w l g X Y p b) (he : OnRay e p b)
    (hz : Between X Y Z) (hm : Switch e side θ d b l p Z) :
    Fan.Shoulder constant θ w l p Z g.disk := by
  refine h.finish hz (e := e) (t := 0) (h.shift e) (by norm_num) ?_
  intro r hr
  let f := oriented e side d r b
  have hd := h.panel.scene.view hr
  refine ⟨f,f,?_⟩
  dsimp only
  rw [add_zero]
  refine ⟨h.pose he hr side,⟨rfl,.inl ⟨rfl,(bends hd e).1⟩⟩,?_,?_⟩
  · intro x hx
    obtain ⟨ha,hb⟩ := hm r hr x (h.chart hr hx)
    unfold f
    simp only [profile,oriented_test hd]
    split
    next ht =>
      rw [face_iff e (ha ht.le),oriented_score]
      exact polar_test hd e b x
    next ht =>
      rw [face_iff e (hb (le_of_not_gt ht)),oriented_score,right_score hd]
      exact membership hd e b x
  intro y _ _
  unfold f
  rw [oriented_score,right_score hd,sub_self,abs_zero]
  positivity

theorem Pin.round (h : Pin θ d u β w l g X Y p b) (he : OnRay e p b)
    (hz : Between X Y Z) (hm : ∀ r ∈ widths, ∀ x : ℂ, dist x (p r) ≤ 4*l →
      (x ∈ Z r ↔ x ∈ polar (θ,r) (r+sign e d))) :
    Fan.Shoulder constant θ w l p Z g.disk := by
  refine h.finish hz (e := e) (h.shift e) (h.shift e) ?_
  intro r hr
  let f := meridian e d r b
  have hd := h.panel.scene.view hr
  refine ⟨f,f,h.pose he hr true,⟨rfl,.inl ⟨rfl,le_rfl⟩⟩,?_,?_⟩
  · intro x hx
    rw [face_iff e (hm r hr x (h.chart hr hx)),profile,ite_self]
    exact polar_test hd e b x
  intro y hy hw
  rw [← right_score hd e b y]
  exact chord_error f hy (bends hd e).2.2 (bends hd e).2.1 hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
