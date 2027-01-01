module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single scale threshold gives all design inequalities for every subsequent angular piece. -/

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


variable {δ K : ℝ}

def Sized (C δ K : ℝ) := 10^60 ≤ K ∧ 1 ≤ δ*K ∧ 16*C ≤ δ*K

theorem sized (hC : 1 ≤ C) (hd : 0 < δ) : ∃ K : ℝ, Sized C δ K := by
  let K := max (10^60:ℝ) (16*C/δ)
  have hk : 16*C ≤ δ*K := (div_le_iff₀' hd).mp (le_max_right ..)
  exact ⟨K,le_max_left ..,by linarith only [hC,hk],hk⟩

theorem Sized.positive (h : Sized C δ K) : 0 < K :=
  lt_of_lt_of_le (by norm_num) h.1

theorem Sized.width (h : Sized C δ K) (hv : Sector.Scale K β U u a) :
    a ≤ δ := hv.width.2.trans ((div_le_iff₀ h.positive).mpr h.2.1)

theorem Sized.product (h : Sized C δ K) (hd : 0 < δ)
    (hβ : 0 < β) (hU : 0 < U) (hv : Sector.Scale K β U u a) :
    Stack.aperture C β * u ≤ δ*a^2 := by
  have hu := hU.trans_le hv.range.1
  unfold Stack.aperture
  linarith only [mul_le_mul_of_nonneg_right h.2.2 (mul_pos hβ hu).le,
    mul_le_mul_of_nonneg_left hv.thin hd.le]

theorem Sized.design (h : Sized C δ K) (hC : 1 ≤ C) (hd : δ ∈ Ioc (0:ℝ) (1/10^60))
    (hβ : 0 < β) (hU : 0 < U) (hv : Sector.Scale K β U u a)
    (hc : Sector.Cell U u s t a) :
    Design a (Stack.aperture C β) U u s t := by
  have hp := zero_lt_one.trans_le hC
  have ha := hv.width.1
  have ht : 10^60*a ≤ u := (mul_le_mul_of_nonneg_right h.1 ha.le).trans hv.tiny
  have hh := h.product hd.1 hβ hU hv
  have hf : 10^60*Stack.aperture C β*u ≤ a^2 := by
    linarith only [hh,mul_le_mul_of_nonneg_right hd.2 (sq_nonneg a)]
  have hb : 0 < Stack.aperture C β := by unfold Stack.aperture; positivity
  refine ⟨hc,⟨ha,(h.width hv).trans hd.2⟩,hb,hU,hv.range,ht,?_,hf⟩
  apply le_of_mul_le_mul_right _ ha
  linarith only [hf,mul_le_mul_of_nonneg_left
    (show a ≤ u by linarith only [ht,ha]) hb.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
