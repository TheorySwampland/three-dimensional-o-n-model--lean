module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Dual

/-! If all earlier coefficients agree, the next difference follows
the exact linear forward or backward recurrence on the fixed spaces. -/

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


open Finset

private theorem exchange {V : Type} [AddCommGroup V] {a b c d : V}
    (h : a-c = b-d) : a-b = c-d :=
  sub_eq_zero.mp ((sub_sub_sub_comm a b c d).trans (sub_eq_zero.mpr h))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem forward_order (h : Center.Test.Predicts v.estimates T)
    {x y : Potential v} (hx : term 0 x = 0) (hy : term 0 y = 0)
    {d : Unit →₀ ℕ} (hxy : Center.Same d.degree x y) :
    term d (advance v T x) - term d (advance v T y) =
      v.U.reduced v.homogeneous v.estimates (term d x - term d y) := by
  let I := v.U.I v.fixed
  let B := (Meet.Restart.Layer.block v.fixed v.homogeneous).comp I
  let C := v.U.C v.estimates
  have hp := (LocalTest.predicts h).average.compressed (E := ↥(State v)) I B C
  have hh := hp.gain hx hy hxy d (Nat.lt_succ_self _)
  rw [Center.remainder,Center.remainder,Center.compressed_lift,Center.compressed_lift,
    map_sub,map_sub] at hh
  simp only [term_linear] at hh
  refine Eq.trans ?_ (map_sub (v.U.reduced v.homogeneous v.estimates) (term d x) (term d y)).symm
  exact exchange hh

theorem backward_order (h : Center.Test.Predicts v.estimates T)
    {x : Potential v} (hx : term 0 x = 0) {g f : Law v}
    {d : Unit →₀ ℕ} (hgf : Center.Same d.degree g f) (z : Test v) :
    term d (prior v T x g) z - term d (prior v T x f) z =
      (term d g - term d f) (LocalTest.reverse v.estimates z) := by
  rw [← LinearMap.sub_apply,← map_sub,prior,prior,← map_sub,lift_term,
    Finset.sum_eq_single_of_mem (0,d) (by simp)]
  · rw [(LocalTest.predicts h).initial _ (by rw [term_linear,hx,map_zero]),map_sub]
    rfl
  rintro ⟨a,b⟩ hab hne
  have he : a+b = d := mem_antidiagonal.mp hab
  have ha : a ≠ 0 := by
    rintro rfl
    exact hne (Prod.ext rfl (by simpa using he))
  have ht := congrArg Finsupp.degree he
  rw [map_add] at ht
  have hu := (Finsupp.degree_eq_zero_iff _).not.mpr ha
  simp only [map_sub,hgf b (by omega),sub_self,map_zero]

def coordinates (H : ℤ → Potential v) (j : ℤ) (i : Fin r) :=
  evaluate (s.reading i).column (H j)

variable {H : ℤ → Potential v} {G : ℤ → Law v}

theorem coordinate_zero (h : Solution v T H G) (j : ℤ) (i) :
    constantCoeff (coordinates s H j i) = 0 := by
  rw [coordinates,← coeff_zero_eq_constantCoeff_apply,evaluate_coeff,h.origin,map_zero]

theorem column_sub (x y : Potential v) (i : Fin r) (d : Unit →₀ ℕ) :
    (s.reading i).column (term d x - term d y) =
      coeff d (evaluate (s.reading i).column x) - coeff d (evaluate (s.reading i).column y) :=
  map_sub (s.reading i).column (term d x) (term d y)

theorem coordinate_equal (h : Solution v T H G) (j : ℤ) (i) (d : Unit →₀ ℕ) :
    (s.reading i).column (term d (H j) - term d (potential s (coordinates s H j))) = 0 := by
  rw [column_sub,state_read s (coordinate_zero s h j)]
  exact sub_self _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
