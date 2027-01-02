module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Annulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Price the three information terms in each orientation. The reciprocal annulus has a uniform gap controlled by the square of its original outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)
open Refined.Blend (Growth)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {P Q R X L B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {p c : ℂ} {s t a b r i o d C ε : ℝ}

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

structure Chain (P Q R : VonNeumannAlgebra H) (Ω : H) (C : ℝ) : Prop where
  inner : Price Q Ω Q.commutant P C
  outer : Price R Ω R.commutant Q C
  full : Price R Ω R.commutant P C

variable {l u : ℝ}

theorem forward (h : Annulus M Ω c l u d C) (hl : l ≤ i) (hu : o ≤ u)
    (hi : i ≤ b) (ho : b ≤ o) (h₁ : i+d ≤ b) (h₂ : b+d ≤ o) :
    Chain (M (ball c i)) (M (ball c b)) (M (ball c o)) Ω C :=
  ⟨h hl (hi.trans (ho.trans hu)) h₁,h (hl.trans hi) (ho.trans hu) h₂,
    h hl (hi.trans (ho.trans hu)) (h₁.trans ho)⟩

theorem reciprocal (hl : 0 < l) (hd : 0 ≤ d) (hb : l ≤ b)
    (hr : r ≤ u) (h : b+d ≤ r) :
    1/r + d/u^2 ≤ 1/b := by
  have hp := hl.trans_le hb
  have hh : b ≤ r := (le_add_of_nonneg_right hd).trans h
  have hq := hp.trans_le hh
  have hu := hq.trans_le hr
  have he : d/u^2 ≤ (r-b)/(b*r) := by
    rw [sq]
    exact div_le_div₀ (sub_nonneg.mpr hh) (le_sub_iff_add_le'.mpr h)
      (mul_pos hp hq) (mul_le_mul (hh.trans hr) hr hq.le hu.le)
  rw [add_comm,← le_sub_iff_add_le]
  refine he.trans_eq ?_
  field_simp

theorem opposite (hm : Seamless M₀) (hc : Corner.Circles G)
    (h : Annulus M₀ G.vacuum c (1/u) (1/l) (d/u^2) C) (hl : 0 < l) (hd : 0 ≤ d)
    (hb : l ≤ b) (hr : r ≤ u) (hh : b+d ≤ r) :
    Price (M₀ (ball c b)).commutant G.vacuum (M₀ (ball c b)) (M₀ (ball c r)).commutant C := by
  have hp := hl.trans_le hb
  have he : b ≤ r := (le_add_of_nonneg_right hd).trans hh
  have hq := hp.trans_le he
  obtain ⟨J,hJ,hj⟩ := Rail.inverse hm hc c
  apply reflect J hJ
  rw [J.image_commutant,J.image_commutant,hj b hp,hj r hq,
    VonNeumannAlgebra.commutant_commutant,VonNeumannAlgebra.commutant_commutant]
  exact h (one_div_le_one_div_of_le hq hr) (one_div_le_one_div_of_le hl (hb.trans he))
    (reciprocal hl hd hb hr hh)

theorem reverse (hm : Seamless M₀) (hc : Corner.Circles G)
    (h : Annulus M₀ G.vacuum c (1/u) (1/l) (d/u^2) C) (hl : 0 < l) (hd : 0 ≤ d)
    (hi : l ≤ i) (ho : o ≤ u) (hb : i ≤ b) (hr : b ≤ o) (h₁ : i+d ≤ b) (h₂ : b+d ≤ o) :
    Chain (M₀ (ball c o)).commutant (M₀ (ball c b)).commutant (M₀ (ball c i)).commutant
      G.vacuum C := by
  constructor <;> rw [VonNeumannAlgebra.commutant_commutant]
  · exact opposite hm hc h hl hd (hi.trans hb) ho h₂
  · exact opposite hm hc h hl hd hi (hr.trans ho) h₁
  exact opposite hm hc h hl hd hi ho (h₁.trans hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
