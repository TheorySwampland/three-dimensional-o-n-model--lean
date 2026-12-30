module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward.Command
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Impose the central measurement after subtracting the full response
of the direct sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward

open Finset MeasureTheory Reference Meet.Green
open Meet.Reading (Hilbert positive)
open Real (exp)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o k T : ℕ} {q : ℕ → Letters A}
    {V : ∀ i, Hilbert (q (o+i)) →ₗ[ℝ] X} {S : ℤ → Pin.Source X E o →L[ℝ] E}
    {L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j)} {W : ∀ _ j : ℕ, Hilbert (q j)}
    {b : ℕ → ℕ → E} {d γ ω C B : ℝ}

def read (o T : ℕ) (V : ∀ i, Hilbert (q (o+i)) →ₗ[ℝ] X) (Y : ∀ j, Hilbert (q j)) : X :=
  ∑ i ∈ range T, V i (Y (o+i))

def Calibrated (o T : ℕ) (V : ∀ i, Hilbert (q (o+i)) →ₗ[ℝ] X)
    (L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j)) (S : ℤ → Pin.Source X E o →L[ℝ] E) : Prop :=
  ∀ f : Pin.Source X E o, read o T V (Source.response L (fun j => S (j-o) f)) = f.1

def decay (o T : ℕ) (V : ∀ i, Hilbert (q (o+i)) →ₗ[ℝ] X) (k : ℕ) (d ω C : ℝ) : Prop :=
  ∀ i < T, ∀ {Y : Hilbert (q (o+i))} {R : ℝ}, Source.Bound (q (o+i)) k d R Y →
    ‖V i Y‖ ≤ C*exp (-(ω*i))*R

def solve (o T : ℕ) (V : ∀ i, Hilbert (q (o+i)) →ₗ[ℝ] X)
    (S : ℤ → Pin.Source X E o →L[ℝ] E) (x : X) (b : ℕ → ℕ → E) (W : ∀ _ j : ℕ, Hilbert (q j)) :=
  coeff S (x-read o T V (Source.direct W)) b

omit [Fintype A] [MeasurableSingletonClass A] in
theorem Calibrated.exact (h : Calibrated o T V L S) (x : X) (b : ℕ → ℕ → E)
    (W : ∀ _ j : ℕ, Hilbert (q j)) :
    read o T V (Source.field L W (solve o T V S x b W)) = x := by
  let f := command o (x-read o T V (Source.direct W)) b
  have he : read o T V (Source.response L (solve o T V S x b W)) =
      x-read o T V (Source.direct W) := h f
  unfold read at he ⊢
  simp only [Source.field,map_add,sum_add_distrib]
  exact sub_eq_iff_eq_add.mp he.symm |>.symm

def expense (C ω γ : ℝ) := C*(1-exp (-(ω-γ)))⁻¹

theorem expense_nonneg (hC : 0 ≤ C) (hω : γ < ω) : 0 ≤ expense C ω γ :=
  mul_nonneg hC (inv_nonneg.mpr (sub_nonneg.mpr (Sensor.ratio hω).le))

theorem decay.bound (h : decay (q := q) o T V k d ω C) (hω : γ < ω) (hC : 0 ≤ C)
    (hB : 0 ≤ B) {Y : ∀ j, Hilbert (q j)}
    (hY : ∀ i < T, Source.Bound (q (o+i)) k d (B*exp (γ*i)) (Y (o+i))) :
    ‖read o T V Y‖ ≤ expense C ω γ*B := by
  rw [read,expense,mul_right_comm]
  refine Sensor.partial_bound (mul_nonneg hC hB) hω T fun i hi =>
    (h i hi (hY i hi)).trans_eq ?_
  rw [← Real.exp_natCast_mul,mul_mul_mul_comm,← Real.exp_add]
  congr 2
  ring

omit [NormedSpace ℝ E] in
theorem decay.direct (h : decay (q := q) o T V k d ω C) (hω : γ < ω) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hT : T ≤ o)
    (hz : Source.Drive q b W (2*o) o k d γ B) :
    ‖read o T V (Source.direct W)‖ ≤ expense C ω γ*B := by
  refine h.bound hω hC hB fun i hi => ?_
  have h₁ := hz.high (o+i) (by omega)
  rwa [discount,Nat.cast_add,add_comm (o:ℤ),add_sub_cancel_right,Int.natAbs_natCast] at h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward
end
