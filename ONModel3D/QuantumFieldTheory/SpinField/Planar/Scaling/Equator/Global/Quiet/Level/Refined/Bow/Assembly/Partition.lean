module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Assembly.Pattern
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Adjacent half intervals and their bisectors have one
common clipping scale. For a half turn the two endpoints coincide,
so their mutual defect vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly

open Real Set
open Bow.Contact (Target)
open Bow.Fan (notch)

variable {u β w l : ℝ} {d : ℝ → ℝ}

theorem Pattern.plus (p : Pattern u β w l d) (t : Target) (b : ℝ) :
    Narrow β w l (piece d b) (combine d (b-u) (b+u)) := by
  let g (θ : ℝ) := notch θ (d θ) b (u/2) (Fan.plus θ (d θ) b (u/2))
  refine ⟨g,fun θ ht => ?_⟩
  have e : Contact.Panel θ (d θ) (2*(u/2)) β w l := by
    rw [show 2*(u/2) = u by ring]
    exact p θ ht
  have hh := Contact.outer_short e b (t _ _ _ _ _ _ b e)
  rw [show 2*(u/2) = u by ring] at hh
  exact hh

theorem Pattern.minus (p : Pattern u β w l d) (t : Target) (b : ℝ) :
    Narrow β w l (overlap d (b-u) (b+u)) (piece d b) := by
  let g (θ : ℝ) := notch θ (d θ) b (u/2) (Fan.minus θ (d θ) b (u/2))
  refine ⟨g,fun θ ht => ?_⟩
  have e : Contact.Panel θ (d θ) (2*(u/2)) β w l := by
    rw [show 2*(u/2) = u by ring]
    exact p θ ht
  have hh := Contact.inner_short e b (t _ _ _ _ _ _ b e)
  rw [show 2*(u/2) = u by ring] at hh
  exact hh

theorem Pattern.divide (p : Pattern u β w l d) (q : Pattern (u/2) β w l d)
    (t : Target) (b : ℝ) (hu : u ≤ π/2 ∨ u = π) : Division β w l d (b-u) b (b+u) := by
  have hh : u/2 ≤ π/2 := by rcases hu with h|h <;> linarith only [h,pi_pos]
  refine ⟨p.outer t b,p.inner t b,p.joined t b,p.met t b,?_,?_,?_,p.plus t b,p.minus t b⟩
  · have he := q.pair t (b-u/2) hh
    rwa [sub_add_cancel,show b-u/2-u/2 = b-u by ring] at he
  · have he := q.pair t (b+u/2) hh
    rwa [show b+u/2+u/2 = b+u by ring,add_sub_cancel_right] at he
  rcases hu with h|rfl
  · exact .inl (p.pair t b h)
  right
  intro z
  ext y
  simp only [piece,cap,disk,mem_ofPred_eq,Latitude.height,cos_add_pi,cos_sub_pi,
    sin_add_pi,sin_sub_pi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly
end
