module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Live

/-! The directional derivative of a decision uses only its own coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

namespace Test.Valid

theorem smooth_applied (hV : V.Valid) (ω : Tape T R) (d : Index T R m) (i : Slot T R) :
    Smooth ((V.scheme ω).coord d) (V.applied ω d i) (V.slope ω d i) := by
  let κ := (V.scheme ω).coord d
  let S := V.live ω d i
  let Y := V.Y (V.plan.site i)
  let A := V.center ω i
  have hm : MeasurableSet S := hV.live_measurable ω d i
  have hs (z : Sample T C) (t : ℝ) : Function.update z κ t ∈ S ↔ z ∈ S :=
    hV.live_shift (ω := ω) (d := d) (i := i) (z := z) t
  have ha : ∀ z t, S.indicator A (Function.update z κ t) = S.indicator A z := by
    intro z t
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem ((hs z t).2 hz),Set.indicator_of_mem hz]
      exact (hV.shift (ω:=ω) (d:=d) (i:=i) (z:=z) t hz.1 hz.2.1).2
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (mt (hs z t).1 hz)]
  have hy : Smooth κ Y fun _ => if V.coord i = κ then 1 else 0 := .coordinate_ite _ _
  have h := (((hy.mul hy).indicator hm hs).sub
    ((Smooth.still_mul ((hV.coefficient ω i).indicator hm) ha hy).const_mul 2)).const_mul
      (V.multiplier ω i)

  have he : V.applied ω d i = fun z => V.multiplier ω i *
      (S.indicator (fun z => Y z * Y z) z - 2 * (S.indicator A z * Y z)) := by
    funext z
    by_cases hz : z ∈ S <;> simp [applied, ← show S = V.live ω d i from rfl, hz, A, Y, sq,mul_assoc]
  rw [he]
  refine h.congr fun z => ?_
  change _ = if V.coord i = κ then
    V.multiplier ω i * S.indicator (fun z => 2 * (Y z - A z)) z else 0
  by_cases hz : z ∈ S <;> by_cases hg : V.coord i = κ <;> simp [hz,hg,A]
  ring_nf
  simp

theorem smooth_base (V : Test T C R m) (κ : Vertex T × C) :
    Smooth κ V.target fun z => ∑ x, if V.axis x = κ then 2 * V.Y x z else 0 := by
  unfold target
  refine Smooth.sum _ fun x _ => ?_
  have hy : Smooth κ (V.Y x) (fun _ => if V.axis x = κ then 1 else 0) := .coordinate_ite _ _
  simp only [sq]
  exact (hy.mul hy).congr fun z => by split <;> ring

end Test.Valid

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
