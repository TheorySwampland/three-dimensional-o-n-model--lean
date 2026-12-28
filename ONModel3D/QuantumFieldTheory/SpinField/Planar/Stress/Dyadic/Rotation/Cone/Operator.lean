module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Budget
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # The low-energy spectral calculus on a general complex Hilbert space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

/-- The spectrum may have arbitrary multiplicity. Only its three
continuous coordinate functions enter the low-energy calculus. -/
structure Modes (K : Type*) [TopologicalSpace K] (C R : ℝ) where
  energy : C(K, ℝ)
  px : C(K, ℝ)
  py : C(K, ℝ)
  lowP : ∀ u, Low C R (energy u) (px u)
  lowQ : ∀ u, Low C R (energy u) (py u)

/-- The image of one is the low-energy projection. -/
abbrev Rep (K H : Type*) [TopologicalSpace K] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :=
  C(K, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)

open scoped CStarAlgebra ComplexConjugate
variable {K H : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C R : ℝ} {z t x y : ℂ}

namespace Modes

variable (D : Modes K C R) (π : Rep K H)

def symbol (z t x y : ℂ) : C(K, ℂ) :=
  ⟨fun u => multiplier R z t x y (D.energy u) (D.px u) (D.py u),
    by unfold multiplier; fun_prop⟩

def transfer (z t x y : ℂ) : H →L[ℂ] H := π (D.symbol z t x y)

def weight (s : ℕ) : C(K, ℂ) :=
  ⟨fun u => Real.exp (-(s * D.energy u)), by fun_prop⟩

def heat (s : ℕ) : H →L[ℂ] H := π (D.weight s)

def middle (s : ℕ) (z t x y : ℂ) : C(K, ℂ) :=
  ⟨fun u => remainder s R z t x y (D.energy u) (D.px u) (D.py u),
    by unfold remainder multiplier; fun_prop⟩

def block (s : ℕ) (z t x y : ℂ) : H →L[ℂ] H := π (D.middle s z t x y)

omit [CompactSpace K] in
theorem split (s : ℕ) (z t x y : ℂ) :
    D.transfer π z t x y = D.heat π s * D.block π s z t x y * D.heat π s := by
  rw [transfer, heat, block, ← map_mul, ← map_mul]
  apply congrArg π
  apply ContinuousMap.ext
  intro u
  exact (reassemble s R z t x y (D.energy u) (D.px u) (D.py u)).symm

theorem norm_heat_le (s : ℕ) : ‖D.heat π s‖ ≤ 1 := by
  refine (NonUnitalStarAlgHom.norm_apply_le π _).trans ?_
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun u => ?_
  change ‖(Real.exp (-(s * D.energy u)) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (D.lowP u).1)

theorem norm_block_le (hC : 0 ≤ C) (hR : 0 < R)
    (h : |(space z.re t x).im| ≤ (time z.re t x).re / 2)
    (hb : C * R ^ (-(1/2:ℝ)) * Real.exp (2 * |z.im|) ≤ 1/16)
    (hy : |y.im| ≤ (time z.re t x).re * Real.exp (-|z.im|) / 16)
    {s : ℕ} (hs : 2 * (s:ℝ) ≤ R * ((time z.re t x).re * Real.exp (-|z.im|)/4)) :
    ‖D.block π s z t x y‖ ≤ 1 := by
  refine (NonUnitalStarAlgHom.norm_apply_le π _).trans ?_
  exact (ContinuousMap.norm_le _ zero_le_one).mpr fun u =>
    (D.lowP u).norm_remainder_le (D.lowQ u) hC hR h hb hy hs

theorem norm_transfer_le (hC : 0 ≤ C) (hR : 0 < R)
    (h : |(space z.re t x).im| ≤ (time z.re t x).re / 2)
    (hb : C * R ^ (-(1/2:ℝ)) * Real.exp (2 * |z.im|) ≤ 1/16)
    (hy : |y.im| ≤ (time z.re t x).re * Real.exp (-|z.im|) / 16) :
    ‖D.transfer π z t x y‖ ≤ 1 := by
  refine (NonUnitalStarAlgHom.norm_apply_le π _).trans ?_
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun u => ?_
  refine ((D.lowP u).norm_multiplier_le (D.lowQ u) hC hR h hb hy).trans ?_
  have ha : 0 ≤ (time z.re t x).re := by linarith only [(abs_nonneg _).trans h]
  have he := (D.lowP u).1
  rw [Real.exp_le_one_iff, neg_nonpos]
  positivity

end Modes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
