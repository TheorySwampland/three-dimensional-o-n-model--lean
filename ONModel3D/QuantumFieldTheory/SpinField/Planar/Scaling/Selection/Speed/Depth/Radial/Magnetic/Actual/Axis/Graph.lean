module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Order

/-! The actual center coordinates follow the neutral step. An induction
compares the forward solution with the stationary graph at every integer. -/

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


include h in
theorem one_step {d : Unit →₀ ℕ} (j : ℤ)
    (ha : Center.Same d.degree (H j) (potential s (z j))) :
    term d (H (j+1)) - term d (potential s (evolve s (z j))) =
      v.U.reduced v.homogeneous v.estimates (term d (H j) - term d (potential s (z j))) := by
  rw [h.forward,← evolve_potential s (coordinate_zero s h j) h.predicts]
  exact forward_order h.predicts (h.origin _) (initial_potential s _) ha

include h in
theorem coordinate_step {n : ℕ}
    (ha : ∀ j, Center.Same n (H j) (potential s (z j))) :
    Tracks s z n := by
  intro j i d hd
  have hstep := one_step s h (d := d) j (fun e he => ha j e (he.trans_le hd))
  have hu := congrArg (s.reading i).column hstep
  rw [(s.reading i).reduced (s.primary i),coordinate_equal s h,smul_zero,
    column_sub,state_read s (centered s (coordinate_zero s h j)),
    sub_eq_zero] at hu
  exact hu

include hν hS hp hQ he h in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem identify_potential (j : ℤ) : H j = potential s (z j) := by
  apply Series.ext
  intro d
  have hw : WellFounded (fun a b : Unit →₀ ℕ => a.degree < b.degree) :=
    (measure fun a : Unit →₀ ℕ => a.degree).wf
  suffices ∀ d j, term d (H j) = term d (potential s (z j)) from this d j
  intro c
  refine hw.induction (C := fun d => ∀ j, term d (H j) = term d (potential s (z j))) c ?_
  intro d ih
  have ha (i) : Center.Same d.degree (H i) (potential s (z i)) :=
    fun e he => ih e he i
  have ht := coordinate_step s h ha
  let F (i) := term d (potential s (z i))
  let U (i) := term d (H i)
  have hF : Forward s (U-F) := by
    constructor
    · intro i
      simp only [Pi.sub_apply,U,F,potential]
      rw [tracked (ht i) _ d le_rfl]
      exact one_step s h i (ha i)
    exact fun i k => coordinate_equal s h i k d
  have hz := ht.finite (coordinate_zero s h) s.dynamics.W d le_rfl
  exact fun i => congrFun (hF.unique hν hS hp hQ he (h.bound _) hz) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
