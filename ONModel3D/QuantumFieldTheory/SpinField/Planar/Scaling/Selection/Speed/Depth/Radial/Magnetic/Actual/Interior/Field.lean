module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reconstruct a small potential in the exponential spatial norm
from the weighted low coefficients, without weakening the rate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp log)
open Reverse (normAt lift center predict Test)
open Meet.Green (discount)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (History margin margin_pos charge_bound)

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype I]
    {q : ℕ → Letters A} {H : History I q} {h : ∀ j S x, 0 < entries (q j) S x}
    {k K : ℕ} {d D r γ x y C : ℝ}

theorem contract (hr : 0 < r) (hγ : γ < -log r) : r*exp γ < 1 := by
  conv_lhs => lhs; rw [← Real.exp_log hr]
  rw [← Real.exp_add,Real.exp_lt_one_iff]
  linarith only [hγ]

theorem field (hk : 1 ≤ k) (hd : 0 < d) (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hγ : 0 < γ) (hγ' : γ < -log r) (hy : 0 < y) (hy' : y ≤ 1) (hx : 0 ≤ x) (hC : 0 < C)
    (hsh : y⁻¹ ≤ y^((3:ℝ)/2)*exp (γ/2*((K:ℝ)/2)))
    (e : H.Estimates h k (3*K+1) d D r y)
    (hu : ∀ i ≤ 2*K, ‖Couple.solve H.M H.b i‖ ≤ C*(x+y^((3:ℝ)/2))*exp (γ*((i:ℤ)-K).natAbs))
    (j : ℕ) (hj : j ≤ 2*K) :
    Source.Bound (q j) k d ((Source.gain (Fintype.card I*D) r γ*C+2*margin D r)*
      exp (γ*((j:ℤ)-K).natAbs)*(x+y^((3:ℝ)/2))) (Couple.total H.M H.L H.b H.W j) := by
  have hj' : j ≤ 3*K+1 := by omega
  have h₁ (i) (hi : i < j) (z : I) :
      Source.Bound (q j) k d (D*r^(j-i)) (H.L i j (Pi.single z 1)) :=
    ⟨_,e.layer j hj' i hi z,Contact.summed_canon _ hk hd (e.layer j hj' i hi z)⟩
  have h₂ (i) (hi : i ∈ range (j+1)) :
      Source.Bound (q j) k d (Spin.Sweep.charge D r y i j) (H.W i j) :=
    ⟨H.w i j,e.retained j hj' i (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  have h₃ := Source.response_bound (j := j) (o := K) (B := C*(x+y^((3:ℝ)/2)))
    (L := H.L) (u := Couple.solve H.M H.b) hk hd hγ.le hr.1.le (contract hr.1 hγ') hD.le
    (by positivity) h₁ (fun i hi => hu i (by omega))
  have h₄ := Source.Bound.sum hk hd h₂
  have h₅ := charge_bound hD hr hy hy' ((half_lt_self hγ).trans hγ').le (half_pos hγ).le
    (half_lt_self hγ).le hsh j
  refine (h₃.add (h₄.mono le_rfl le_rfl h₅) hk hd).mono le_rfl le_rfl ?_
  rw [discount]
  have h₆ := margin_pos hD hr.2
  linarith only [mul_nonneg (mul_nonneg h₆.le (Real.exp_pos (γ*((j:ℤ)-K).natAbs)).le) hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
