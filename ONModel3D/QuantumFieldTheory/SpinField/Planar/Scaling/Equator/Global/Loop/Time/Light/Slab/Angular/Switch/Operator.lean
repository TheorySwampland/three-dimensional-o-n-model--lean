module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Switch.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Switch.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Norm
import Mathlib.Analysis.CStarAlgebra.Hom

/-! # Finite periodic operators on marked angular coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy Matrix
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable {T : Type*} [DecidableEq T] [Fintype T] {n : ℕ} {s : Finset Bit}
  (q : Sweep.Site → T) (hfit : ∀ j ∈ s, j.2 < n)

/-- Lift a local matrix to all finite periodic angular configurations. -/
def matrixPeriod (M : Matrix (Row s) (Row s) ℂ) : Matrix (T → Bits n) (T → Bits n) ℂ :=
  ∑ x, ∑ y, M x y • unitPeriod q hfit x y

/-- A lifted matrix entry vanishes unless the complementary records agree. -/
theorem matrixPeriod_apply (hq : Set.InjOn q (↑(s.image Prod.fst)))
    (M : Matrix (Row s) (Row s) ℂ) (u v : T → Bits n) :
    matrixPeriod q hfit M u v =
      if periodRest q hfit u = periodRest q hfit v
      then M (periodRead q hfit u) (periodRead q hfit v) else 0 := by
  have he (x y : Row s) : unitPeriod q hfit x y u v =
      if periodRead q hfit u = x ∧ periodRead q hfit v = y ∧
          periodRest q hfit v = periodRest q hfit u then 1 else 0 := by
    simp only [unitPeriod, hitPeriod_iff_read, eq_writePeriod_iff q hfit hq]
  by_cases h : periodRest q hfit u = periodRest q hfit v
  · rw [ite_eq_left h]
    simp only [matrixPeriod, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, he, h.symm,
      and_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (periodRead q hfit u)]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · rw [ite_eq_right h]
    simp only [matrixPeriod, Matrix.sum_apply, Matrix.smul_apply, he, Ne.symm h,
      and_false, ite_false, smul_zero, Finset.sum_const_zero]

/-- The lifted matrix is a tensor with the identity in the complementary coordinate. -/
theorem matrixPeriod_tensor (hq : Set.InjOn q (↑(s.image Prod.fst)))
    (M : Matrix (Row s) (Row s) ℂ) :
    matrixPeriod q hfit M = reindexStarAlgEquiv ℂ ℂ (periodSplit q hfit hq).symm
      (M ⊗ₖ (1 : Matrix ({p : T × Fin n // p ∉ periodSupport q hfit} → Bool)
        ({p : T × Fin n // p ∉ periodSupport q hfit} → Bool) ℂ)) := by
  ext u v
  rw [matrixPeriod_apply q hfit hq]
  change (if periodRest q hfit u = periodRest q hfit v then
      M (periodRead q hfit u) (periodRead q hfit v) else 0) =
    M (periodRead q hfit u) (periodRead q hfit v) *
      (1 : Matrix ({p : T × Fin n // p ∉ periodSupport q hfit} → Bool)
        ({p : T × Fin n // p ∉ periodSupport q hfit} → Bool) ℂ)
        (periodRest q hfit u) (periodRest q hfit v)
  simp [Matrix.one_apply, mul_ite]

theorem norm_matrixPeriod_le (hq : Set.InjOn q (↑(s.image Prod.fst)))
    (M : Matrix (Row s) (Row s) ℂ) :
    ‖matrixPeriod q hfit M‖ ≤ ‖M‖ := by
  let e := reindexStarAlgEquiv ℂ ℂ (periodSplit q hfit hq).symm
  rw [matrixPeriod_tensor q hfit hq M, NonUnitalStarAlgHom.norm_map e e.injective]
  exact Wave.norm_right M

theorem matrixPeriod_star (hq : Set.InjOn q (↑(s.image Prod.fst)))
    (M : Matrix (Row s) (Row s) ℂ) :
    matrixPeriod q hfit (star M) = star (matrixPeriod q hfit M) := by
  rw [matrixPeriod_tensor q hfit hq, matrixPeriod_tensor q hfit hq, ← map_star, Wave.star_tensor,
    star_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
