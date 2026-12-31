module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Panel

/-! At degree d+1 the nonlinear row contains the signed row acting
on posterior order d and the reference law acting on posterior order
d+1. Pair this with the centered potential at the same degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power

open Finset Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Row Test)
open Actual.Update.Dual (reading)
open scoped Classical

abbrev Pair (A : Type) (s : ℕ) := Layers A × Row A s

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s : ℕ} {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

def update (s d : ℕ) (v : Pair A s) : Pair A s :=
  (Field.source hc hq z d v.1,
    reading hc hq d v.1 v.2 + reading hc hq (d+1) v.1 (average hz s))

theorem update_form (s d : ℕ) : Form (d+1) (update hc hq hz s d) := by
  let u := LinearMap.fst ℝ (Layers A) (Row A s)
  let v := LinearMap.snd ℝ (Layers A) (Row A s)
  have h₀ := (source_form hc hq z d).pre u
  have h₁ := ((response_form hc hq s d).pre u).next v (compose A s)
  have h₂ := ((response_form hc hq s (d+1)).pre u).map (compose A s (average hz s))
  exact h₀.pair (h₁.add h₂)

theorem update_zero (s d : ℕ) (v : Pair A s) :
    (update hc hq hz s (d+1) v).2 1 = 0 := by
  simp only [update,LinearMap.add_apply,Dual.reading_one,add_zero]

theorem update_scale (s d : ℕ) (v : Pair A s) (t : ℝ) :
    update hc hq hz s d (t • v) = t^(d+1) • update hc hq hz s d v :=
  (update_form hc hq hz s d).scale t v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power
end
