module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rescale the two endpoint prices and the delayed pencil price to one sector estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace


open Stack.Portal (Rigid)
open Refined.Stack (Local stage probe)

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z : ℂ}


variable {K D B σ : ℝ}

def total (E C K D B : ℝ) :=
  8000000*(10^65*E*16*C)*D+B*(4*10^40*K)

theorem buffer_term (hK : 0 < K) (hβ : 0 < β) (hu : 0 < u) (ha : a ≤ 1)
    (hv : Sector.Scale K β U u a) :
    a^5 ≤ 4*10^40*K*(β/u)*a^2 := by
  have hp := hv.width.1
  have ht : u^2 ≤ 4 := (pow_le_pow_left₀ hu.le
    (show u ≤ 2 by linarith only [hv.range.2,pi_lt_four]) 2).trans_eq (by norm_num)
  have hh : a^2 ≤ 4*10^40*K*(β/u) := by
    rw [← mul_div_assoc,le_div_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_right hv.usable hu.le,
      mul_le_mul_of_nonneg_left ht (mul_pos hK hβ).le]
  have hl := pow_le_pow_of_le_one hp.le ha (by decide : 4 ≤ 5)
  linarith only [hl,mul_le_mul_of_nonneg_right hh (sq_nonneg a)]

theorem sum_cost (hE : 1 ≤ E) (hC : 1 ≤ C) (hK : 0 < K) (hD : 0 < D)
    (hB : 0 < B) (hβ : 0 < β) (hu : 0 < u) (ha : a ≤ 1)
    (hv : Sector.Scale K β U u a) :
    8000000*lag E (Stack.aperture C β) u*(D*a^(1+σ))+B*a^5 ≤
      total E C K D B*(β/u)*a^(1+min σ 1) := by
  have hp := hv.width.1
  have hc := zero_lt_one.trans_le hC
  have he := zero_lt_one.trans_le hE
  have hm := rpow_le_rpow_of_exponent_ge hp ha (add_le_add (le_refl (1:ℝ)) (min_le_left σ 1))
  have hn := rpow_le_rpow_of_exponent_ge hp ha (add_le_add (le_refl (1:ℝ)) (min_le_right σ 1))
  rw [show (1:ℝ)+1=2 by norm_num,rpow_two] at hn
  rw [total,add_mul,add_mul]
  refine add_le_add ?_ ?_
  · unfold lag Stack.aperture
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hD.le)
      (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left ((buffer_term hK hβ hu ha hv).trans
    (mul_le_mul_of_nonneg_left hn (by positivity))) hB.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
