module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Second
import Mathlib.Tactic.Linarith

/-! At energy one, stationarity removes every even word from the
pairing with an internal-invariant eigenstate. Odd words already
vanish by internal parity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open QFTInfra.CFT Stress.Insertion.Radial
open Stress.Fusion.Odd (StationaryTerm)
open scoped InnerProductSpace

private theorem balanced_even {n : ℕ} {l : Fin n → Fin 2} (h : Mirror.Balanced l) :
    _root_.Even n := by
  have hs (i : Fin n) :
      (if l i = 0 then (-1:ℝ) else 1) * (if l i = 1 then -1 else 1) = -1 := by
    rcases (show l i = 0 ∨ l i = 1 by omega) with h₀ | h₁
    · simp [h₀]
    · simp [h₁]
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ) ≠ 1)).mp
  calc
    _ = ∏ i : Fin n, (-1:ℝ) := by rw [Fin.prod_const]
    _ = ∏ i : Fin n, (if l i = 0 then (-1:ℝ) else 1) * (if l i = 1 then -1 else 1) :=
      Finset.prod_congr rfl (fun i _ => (hs i).symm)
    _ = 1 := by rw [Finset.prod_mul_distrib, h 0, h 1, one_mul]

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

theorem one_zero (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hs : ∀ a : Word, _root_.Even a.length → StationaryTerm 1
      (fun s => ⟪vector G Δ a,flow G Δ s (vector G Δ a)⟫_ℝ))
    {x : Space G Δ} (hx : Eigen G Δ 1 x) (hi : Mirror.Internal x) : x = 0 := by
  have hhalf : UnitRadius (1/2 : ℝ) := ⟨by norm_num,by norm_num⟩
  have hw (a : Word) : ⟪x,vector G Δ a⟫_ℝ = 0 := by
    by_cases he : _root_.Even a.length
    · have hz := Stress.Fusion.Odd.Second.band_zero hc hb hx.band
        (Stress.Fusion.Odd.Second.difference hc hb (hs a he) hhalf)
      rw [inner_sub_right, ← flow_symm hc hb hhalf, hx _ hhalf, Real.rpow_one,
        real_inner_smul_left] at hz
      linarith only [hz]
    exact hi a (fun ha => he (balanced_even ha))
  have hall (y : Space G Δ) : ⟪x,y⟫_ℝ = 0 := by
    refine (dense_lift G Δ).induction_on (p := fun z => ⟪x,z⟫_ℝ = 0) y
      (isClosed_eq (innerSL ℝ x).continuous continuous_const) fun p => ?_
    rw [← lin_vector, lin_combine]
    simp only [combine,inner_sum,real_inner_smul_right,hw,mul_zero,Finset.sum_const_zero]
  exact inner_self_eq_zero.mp (hall x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
