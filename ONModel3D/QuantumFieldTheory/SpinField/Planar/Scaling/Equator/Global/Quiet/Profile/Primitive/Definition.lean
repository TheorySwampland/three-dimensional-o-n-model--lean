module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Price

/-! A scalar primitive at one physical scale. The same lattice reading
is tested at every real radius in the interval. The exponent of the
wall price is the rate of the sample itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter

structure Primitive (ν : Grid.Law) (V : Fin 3 → Observable) (R M c C r size : ℝ)
    (A : Observable) : Prop where
  scalar : Scalar A
  reading : ∀ u ∈ Icc (exp (-(c*M))) (exp (c*M)), Reading ν (u*R/2) A
  price : ∀ u ∈ Icc (exp (-(c*M))) (exp (c*M)),
    prediction A ⌊u*R⌋₊ ≤ C * size * (u^3)⁻¹ * max (u^r) (u^(-r))
  residual : ∀ u ∈ Icc (exp (-(c*M))) (exp (c*M)),
    m (u*R) (V + (1/3 : ℝ) • grad R A) ≤ C * exp (-(c*M))

namespace Primitive

variable {ν : Grid.Law} {V : Fin 3 → Observable} {R M c C r size u : ℝ} {A : Observable}

theorem component (h : Primitive ν V R M c C r size A) (i : Fin 3)
    (hu : u ∈ Icc (exp (-(c*M))) (exp (c*M))) :
    prediction (V i + (1/3 : ℝ) • grad R A i) ⌊u*R⌋₊ ≤ C * exp (-(c*M)) :=
  (prediction_le_m (u*R) (V + (1/3 : ℝ) • grad R A) i).trans (h.residual u hu)

theorem at_one (h : Primitive ν V R M c C r size A) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    Reading ν (R/2) A ∧ prediction A ⌊R⌋₊ ≤ C * size ∧
      m R (V + (1/3 : ℝ) • grad R A) ≤ C * exp (-(c*M)) := by
  have hu : (1:ℝ) ∈ Icc (exp (-(c*M))) (exp (c*M)) :=
    ⟨exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hM)),one_le_exp (mul_nonneg hc hM)⟩
  simpa using And.intro (h.reading 1 hu) (And.intro (h.price 1 hu) (h.residual 1 hu))

end Primitive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
end
