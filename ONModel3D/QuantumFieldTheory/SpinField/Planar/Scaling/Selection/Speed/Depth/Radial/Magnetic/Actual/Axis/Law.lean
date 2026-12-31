module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Graph

/-! The reverse row is the stationary law evaluated along the same
coordinates. Finite differences remove the candidate before using the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis

open Critical Filter Module Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open LocalTest (regular)
open Letter.Packet.Field (Model)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)


open Letter.Packet.Field.Low (Setup)
open Letter
open MvPowerSeries
variable {v} {r : ℕ} (s : Setup v r)
    {a : Fin r → MvPowerSeries Unit ℝ} {T : Kernel v}


open NonGaussian

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Letter.Packet.Field.Low.Outer v)
    {H : ℤ → Potential v} {G : ℤ → Law v} (h : Solution v T H G)

local notation "z" => coordinates s H


include hν hS hp hQ he h

theorem motion (j : ℤ) : z (j+1) = evolve s (z j) := by
  funext i
  apply MvPowerSeries.ext
  intro d
  have hx (i) : Center.Same d.degree (H i) (potential s (z i)) := by
    rw [identify_potential s hν hS hp hQ he h i]
    exact fun _ _ => rfl
  exact coordinate_step s h hx j i d le_rfl

theorem identify_law (j : ℤ) : G j = law s (z j) := by
  have hz := coordinate_zero s h
  have hw : WellFounded (fun a b : Unit →₀ ℕ => a.degree < b.degree) :=
    (measure fun a : Unit →₀ ℕ => a.degree).wf
  have hm := motion s hν hS hp hQ he h
  have hl (i) : law s (z i) = prior v T (H i) (law s (z (i+1))) := by
    rw [hm,identify_potential s hν hS hp hQ he h i,evolve_law s (hz i) h.predicts]
  apply Series.ext
  intro c
  suffices ∀ d i, term d (G i) = term d (law s (z i)) from this c j
  intro d
  refine hw.induction (C := fun d => ∀ i, term d (G i) = term d (law s (z i))) d ?_
  intro d ih
  by_cases hd : d = 0
  · intro i
    rw [hd,h.initial,initial_law]
  let F (i) := term d (law s (z i))
  let U (i) := term d (G i)
  have hF : Backward (U-F) := by
    constructor
    · intro i
      have hc := congrArg (coeff d) (state_mass s (hz i))
      rw [evaluate_coeff,coeff_one,ite_eq_right hd] at hc
      exact sub_eq_zero.mpr ((h.unit i d hd).trans hc.symm)
    intro i x
    simp only [Pi.sub_apply,U,F,LinearMap.sub_apply]
    rw [h.backward i,hl i]
    exact backward_order h.predicts (h.origin _) (d := d) (fun e he => ih e he (i+1)) x
  have ht : Tracks s z d.degree := fun i k _ _ => by rw [hm]
  have hf := ht.finite hz s.dynamics.Q d le_rfl
  exact fun i => congrFun (hF.unique (h.price d hd) hf) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
