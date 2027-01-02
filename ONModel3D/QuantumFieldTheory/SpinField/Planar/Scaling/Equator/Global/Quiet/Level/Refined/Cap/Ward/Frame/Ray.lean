module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Radial
import Mathlib.Tactic.Ring

/-! Homogeneous coordinates for the Euclidean point and its squared
radius. Encoding a nonzero test density on the positive ray lets
local chart changes be compared without extending them across a pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}

@[ext]
structure Coord where
  unit : ℝ
  sq : ℝ
  p : Point 2

def atScale (x : Point 2) (r : ℝ) : Coord := ⟨r,r*Cayley.height x,r • x⟩

theorem injective (hr : 0 < r) (h : atScale x r = atScale y t) : r = t ∧ x = y := by
  have he : r = t := congrArg Coord.unit h
  subst t
  exact ⟨rfl,smul_right_injective _ hr.ne' (congrArg Coord.p h)⟩

def ray (Δ : ℝ) (f : Test Q c) (z : Coord) (w : ℝ) :=
  ∃ x r, 0 < r ∧ atScale x r = z ∧ f.f x ≠ 0 ∧ r^(Δ-3) * f.f x = w

def Push (Δ : ℝ) (f g : Test Q c) (A : Coord → Coord) : Prop :=
  ∀ z w, ray Δ f z w → ray Δ g (A z) w

variable {A B : Coord → Coord}

theorem Push.then_move (h : Push Δ f g A) (h' : Push Δ g k B) :
    Push Δ f k (B ∘ A) := fun z w hz => h' _ w (h z w hz)

theorem Push.replace (h : Push Δ f g A) (he : ∀ z, A z = B z) :
    Push Δ f g B := fun z w hz => (he z) ▸ h z w hz

theorem ray_iff (hr : 0 < r) {w : ℝ} :
    ray Δ f (atScale x r) w ↔ f.f x ≠ 0 ∧ r^(Δ-3) * f.f x = w := by
  refine ⟨?_,fun h => ⟨x,r,hr,rfl,h⟩⟩
  rintro ⟨y,s,_,he,hu⟩
  obtain ⟨rfl,rfl⟩ := injective hr he.symm
  exact hu

theorem agree (h : Push Δ f g id) (hx : f.f x ≠ 0) : g.f x = f.f x := by
  have he := h _ _ ((ray_iff (Δ := Δ) one_pos).mpr ⟨hx,rfl⟩)
  simpa only [one_rpow,one_mul] using ((ray_iff one_pos).mp he).2

theorem equal (h : Push Δ f g id) (h' : Push Δ g f id) : f = g := by
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  by_cases hf : f.f x = 0
  · by_cases hg : g.f x = 0
    · exact hf.trans hg.symm
    exact agree h' hg
  exact (agree h hf).symm

theorem changes (h : ∀ x, f.f x ≠ 0 → ∃ y t, 0 < t ∧
    (∀ r : ℝ, A (atScale x r) = atScale y (r*t)) ∧
    g.f y = t^(3-Δ) * f.f x) : Push Δ f g A := by
  rintro _ _ ⟨x,r,hr,rfl,hx,rfl⟩
  obtain ⟨y,t,ht,he,hg⟩ := h x hx
  rw [he,ray_iff (mul_pos hr ht),hg]
  refine ⟨mul_ne_zero (rpow_pos_of_pos ht _).ne' hx,?_⟩
  rw [mul_rpow hr.le ht.le,mul_assoc,← mul_assoc _ _ (f.f x),
    ← rpow_add ht,show Δ-3+(3-Δ) = 0 by ring,rpow_zero,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
