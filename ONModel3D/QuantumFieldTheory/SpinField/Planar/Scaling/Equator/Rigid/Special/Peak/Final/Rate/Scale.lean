module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Inequalities between the logarithmic scales.
A separate aperture is kept for each of the two slowest
rates, since only one of them controls the optical variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Rate

open Final.Boundary

variable {B J₀ K m n R h G C A ε L J κ M : ℝ}

structure Scale (L T J M d f q m n x : ℝ) : Prop where
  positive : 0 ≤ M
  deep : 2 ≤ n
  rate : x ≤ n
  width : n ≤ m
  base : 100*m ≤ q
  optical : 100*(L*m) ≤ q
  source : 100*(T*m) ≤ q
  geometric : 100*(J*m) ≤ q
  sensor : 100*q ≤ f
  field : 100*f ≤ d
  slow : 100000000*d ≤ M

variable {T d f q x V : ℝ}

namespace Scale

variable (a : Scale L T J M d f q m n x)
include a

theorem upper (hb : 1 ≤ B) (hj : 1 ≤ J₀) (hk : 1 ≤ K) (hc : 1 ≤ C)
    (hv : 1 ≤ V) (hg : G ∈ Icc (0:ℝ) (exp (T*m))) (hl : Growth B J₀ K L) :
    Final.Boundary.full B (exp m) (exp f) G J₀ (cost K (exp m) (exp (-q))) (V/exp d) n C
      (exp (J*m)) (exp (-q)) ≤ (V + 1 + 2*Approx.loss C)*exp (-(2*x)) :=
  exponential hb hj hk hc hv hg hl a.width (one_le_two.trans (a.deep.trans a.width))
    (by linarith only [a.deep,a.rate,a.width,a.base,a.optical,a.sensor,a.field])
    (by linarith only [a.deep,a.rate,a.width,a.base,a.optical,a.source,a.sensor])
    (by linarith only [a.deep,a.rate,a.width,a.base,a.geometric])

theorem small : exp (-q) ∈ Ioc (0:ℝ) (1/100) ∧ exp (-q) ≤ exp (-n) := by
  have hh : 100 ≤ q := by linarith only [a.deep,a.width,a.base]
  refine ⟨⟨exp_pos _,?_⟩,exp_le_exp.mpr (by linarith only [a.deep,a.width,a.base])⟩
  rw [exp_neg,one_div]
  exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr (by linarith only [hh,add_one_le_exp q])

theorem narrow : 100*exp (J*m)^3*exp (-q) ≤ 1 := by
  rw [mul_assoc,← exp_natCast_mul,← exp_add]
  have h : 100 ≤ exp (100:ℝ) := by linarith only [add_one_le_exp (100:ℝ)]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_one_iff]
  push_cast
  linarith only [a.deep,a.width,a.base,a.geometric,a.sensor]

theorem slope (hk : K ≤ exp m) : cost K (exp m) (exp (-q)) ≤ exp d := by
  unfold cost
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (exp_pos _).le)
    (by positivity : 0 ≤ (exp (-q))⁻¹^4)).trans ?_
  rw [← exp_neg,neg_neg,← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  push_cast
  linarith only [a.deep,a.width,a.base,a.sensor,a.field]

end Scale

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
