module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Every omitted pair of shell indices has combined length at least T − 1. This pays the number of indices and the fixed dimensions of both template rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured

open Finset Filter Real WordJet Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open scoped Matrix Classical Topology

variable {κ : Type} [Fintype κ] {δ A C D : ℝ} {j n T k : ℕ}


def Affordable (κ : Type) [Fintype κ] (δ : ℝ) (T : ℕ) : Prop :=
  ((Fintype.card κ:ℝ)^2 * exp δ) * (T:ℝ)^2 ≤ exp (δ/2*T)

theorem affordable (κ : Type) [Fintype κ] (hδ : 0 < δ) :
    ∀ᶠ T in atTop, Affordable κ δ T :=
  Relay.Clock.polynomial (half_pos hδ) _ 2

theorem omitted (hδ : 0 < δ) (hn : n ∈ Ico (T-(j+1)) T)
    {x y z : Direction} (hx : testNorm k 1 x ≤ exp (A-δ*n))
    (hy : testNorm k 1 y ≤ exp D) (hz : testNorm k 1 z ≤ exp (C-δ*j)) :
    testNorm k 1 (x*y*z) ≤ exp δ * exp (A+D+C-δ*T) := by
  have he : (T:ℝ) ≤ n+j+1 := by
    obtain ⟨hl,_⟩ := mem_Ico.mp hn
    exact_mod_cast (show T ≤ n+j+1 by omega)
  have hh := (map_mul_le_mul ..).trans (mul_le_mul hx hy (apply_nonneg ..) (exp_pos _).le)
  refine ((map_mul_le_mul ..).trans (mul_le_mul hh hz (apply_nonneg ..) (mul_nonneg (exp_pos _).le (exp_pos _).le))).trans ?_
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he hδ.le]

theorem count {ι : Type} {s : Finset ι} {f : ι → Direction} {B : ℝ}
    (hB : 0 ≤ B) (hc : s.card ≤ n) (hf : ∀ i ∈ s, testNorm k 1 (f i) ≤ B) :
    testNorm k 1 (∑ i ∈ s, f i) ≤ n*B := by
  refine (map_sum_le_sum ..).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hB

theorem price (h : Affordable κ δ T) (A D C : ℝ) :
    T*(Fintype.card κ*(T*(Fintype.card κ*(exp δ * exp (A+D+C-δ*T))))) ≤
      exp (A+D+C-δ/2*T) := by
  calc
    _ = (((Fintype.card κ:ℝ)^2*exp δ)*(T:ℝ)^2)*exp (A+D+C-δ*T) := by ring
    _ ≤ exp (δ/2*T)*exp (A+D+C-δ*T) :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
