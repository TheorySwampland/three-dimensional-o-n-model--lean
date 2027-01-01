module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Wall
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Take the jet derivative of a single lifted contraction. The coefficient on the inverse term is the negative derivative of the inverse pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Letter.Period.Magnetic.Insertion.Tree.Route (Words Adjacent Tangent Dual)
open Spherical Spherical.Mixed
open UniqueCFT.Rigidity.Arc (Jet)
open Critical (Spacing)
open scoped Classical

variable {κ ι : Type} {n : ℕ} [Fintype κ] (b : Book κ)
    {W : Letter.Period.Magnetic.Insertion.Tree.Route.Test (n+1)} {V H : Letter.Period.Magnetic.Insertion.Tree.Route.Test n}
    {D' : Module.End (Jet ℂ (n+1)) (κ → Jet ℂ (n+1))}
    {D : Module.End (Jet ℂ n) (κ → Jet ℂ n)} {C : Matrix κ κ (Jet ℂ n)}
    {x : Words (n+1)} {v d : Words n} (z u : Atlas.Space)

theorem tangent_lift (h : Tangent x v d) :
    Tangent (lift _ u z x) (lift _ u z v) (lift _ u z d) := by
  intro W V H hv
  have hi : Adjacent (induced W u z) (induced V u z) (induced H u z) := by
    constructor
    · intro O
      simp only [induced,LinearMap.comp_apply,AlgHom.toLinearMap_apply,lift_word]
      exact hv.base _
    intro O
    simp only [induced,LinearMap.comp_apply,AlgHom.toLinearMap_apply,lift_word]
    exact hv.dot _
  exact h _ _ _ hi

def correction (V H : Letter.Period.Magnetic.Insertion.Tree.Route.Test n) (D : Module.End (Jet ℂ n) (κ → Jet ℂ n))
    (C : Matrix κ κ (Jet ℂ n)) (q : Sphere) (v d : Words n) (i j : κ) :=
  let r : Words n := lift _ u z (b.rear _ q j)
  (-(C i j * V (r * v))) + Book.entry D i j * (H (r * v) + V (r * d))

variable (h : Adjacent W V H) (hd : Dual D' D C) (hx : Tangent x v d)
local notation "frontAt" => fun (m : ℕ) (q : Sphere) i => lift (Jet ℂ m) u z (b.front _ q i)
local notation "rearAt" => fun (m : ℕ) (q : Sphere) i => lift (Jet ℂ m) u z (b.rear _ q i)
include h hd hx

theorem entry_dot (q : Sphere) (i j : κ) :
    let t := Book.entry D' i j * W (rearAt (n+1) q j * x)
    Book.entry D i j * V (rearAt n q j * v) = Jet.project n t ∧
      correction b z u V H D C q v d i j = Jet.dot n t := by
  have hr : Tangent (rearAt (n+1) q j * x) (rearAt n q j * v) (rearAt n q j * d) := by
    simpa only [map_zero,zero_mul,zero_add] using
      (tangent_lift z u (Tangent.rear b q j)).mul hx
  obtain ⟨h₁,h₂⟩ := hr W V H h
  dsimp only [correction]
  rw [map_mul (Jet.project n),Jet.dot_mul,← h₁,← h₂,hd.dot,hd.base]
  exact ⟨rfl,by ring⟩

theorem tangent_strip (q : Sphere) :
    Tangent (strips W D' (frontAt (n+1) q) (rearAt (n+1) q) x)
      (strips V D (frontAt n q) (rearAt n q) v)
      (∑ i, (∑ j, correction b z u V H D C q v d i j) • frontAt n q i) := by
  refine Tangent.sum fun i _ => ?_
  let t := ∑ j, Book.entry D' i j * W (rearAt (n+1) q j * x)
  have hc : (∑ j, Book.entry D i j * V (rearAt n q j * v)) = Jet.project n t := by
    unfold t
    rw [map_sum]
    exact sum_congr rfl fun j _ => (entry_dot b z u h hd hx q i j).1
  have ht : (∑ j, correction b z u V H D C q v d i j) = Jet.dot n t := by
    unfold t
    rw [map_sum]
    exact sum_congr rfl fun j _ => (entry_dot b z u h hd hx q i j).2
  simpa only [map_zero,smul_zero,add_zero] using (tangent_lift z u (Tangent.front b q i)).smul hc ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
