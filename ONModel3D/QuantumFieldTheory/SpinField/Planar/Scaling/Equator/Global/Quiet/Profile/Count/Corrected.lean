module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same wall fits the scalar, its discrete derivative and the
original divergence. Its volume cancels the full cubic power in the
scalar price, leaving only the sample rate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Set Real Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter
open Primitive (defect)

structure Prepared (R u P e : ℝ) (A : Observable) (Y : Fin 3 → Observable) : Prop where
  scale : 0 < R
  radius : u ∈ Ioc 0 1
  room : 128 ≤ u*R
  scalar : IsScalarProbe A
  inner_scalar : DependsOn A (box (inner R u) : Set Site)
  vector : ∀ i, IsScalarProbe (Y i)
  inner_vector : ∀ i, DependsOn (Y i) (box (inner R u) : Set Site)
  price : u^3 * prediction A (inner R u) ≤ P
  error : m (u/64*R) Y ≤ e

variable {ν : Grid.Law} {V : Fin 3 → Observable} {A : Observable}
    {u R t C r a M c : ℝ}

private theorem factor_bound (hu : u ∈ Ioc 0 1) (hr : r ∈ Icc 0 1) :
    max ((u/64)^r) ((u/64)^(-r)) ≤ 64*u^(-r) := by
  have h := hu.1
  have hp : 0 < u/64 := by positivity
  have hs : u/64 ≤ 1 := by linarith only [hu.2]
  have h₁ := rpow_le_rpow_of_exponent_ge hp hs (neg_le_self hr.1)
  rw [max_eq_right h₁,div_rpow h.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 64),
    div_inv_eq_mul,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg h.le _)
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 64) hr.2

theorem prepare (hν : IsFreeBoundaryState betaChi ν)
    (h : Primitive ν V R M c C r a A) (hR : 0 < R) (hu : u ∈ Ioc 0 1)
    (ht : 128 ≤ u*R) (hr : r ∈ Icc 0 1) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hw : u/64 ∈ Icc (exp (-(c*M))) (exp (c*M)))
    (hp : Polar V) (hv : ∀ i, Reading ν (u/64*R/2) (V i)) :
    Prepared R u (64^4*C*a*u^(-r)) (C*exp (-(c*M))) A (defect R V A) := by
  have hx := h.reading _ hw
  have hy : Polar (defect R V A) := hp.add ((h.scalar.grad R).smul _)
  have hz (i : Fin 3) : Reading ν (u/64*R) (defect R V A i) := by
    have h₁ := (hx.grad hν (by linarith only [ht]) R i).smul (1/3:ℝ)
    exact ((hv i).mono (by linarith only [ht])).add (h₁.mono (by linarith only [ht]))
  refine ⟨hR,hu,ht,⟨hx.bounded,⟨_,hx.support⟩,h.scalar.invariant⟩,
    (hx.mono (show u/64*R/2 ≤ u/64*R by linarith only [ht])).support,
    fun i => ⟨(hz i).bounded,⟨_,(hz i).support⟩,hy.invariant i⟩,
    fun i => (hz i).support,?_,h.residual _ hw⟩
  have h₀ := hu.1
  have h₁ := (h.price _ hw).trans (mul_le_mul_of_nonneg_left (factor_bound hu hr) (by positivity))
  refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg h₀.le 3)).trans_eq ?_
  rw [div_pow,inv_div]
  calc
    _ = (u^3 * ((64:ℝ)^3/u^3)) * (C*a*(64*u^(-r))) := by ring
    _ = _ := by
      rw [mul_div_cancel₀ _ (pow_pos h₀ _).ne']
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
