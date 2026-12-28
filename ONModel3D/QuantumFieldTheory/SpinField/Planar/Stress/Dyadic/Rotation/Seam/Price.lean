module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Axis

/-! # Transferring the chart bounds to the selected angular readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Harmonic
open Real (exp)

variable {N C : ℝ}

theorem bounded_sum (hn : 2000 ≤ N) (hc : 0 ≤ C) :
    exp (C*N^17) + seamCost N ≤ exp ((C+1)*N^17) := by
  have hp : 1 ≤ N := by linarith
  have hu : 1 ≤ exp (C*N^17) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hc (pow_nonneg (zero_le_one.trans hp) _))
  have ht : 2 ≤ exp (N^17) := by
    linarith only [Real.add_one_le_exp (N^17),one_le_pow₀ (n:=17) hp]
  rw [add_mul, one_mul, Real.exp_add]
  linarith only [hu,eps_le_one hn,mul_le_mul_of_nonneg_left ht (Real.exp_pos (C*N^17)).le]

theorem trace_sum (hn : 2000 ≤ N) :
    exp (-(2*N^9)) + seamCost N ≤ exp (-(N^9)) := by
  have hp : 1 ≤ N := by linarith
  have h₁ : seamCost N ≤ exp (-(2*N^9)) :=
    Real.exp_le_exp.mpr (neg_le_neg (by
      linarith only [decay_order hn (by decide : 9 < 21),one_le_pow₀ (n:=9) hp]))
  have h₂ : 2 ≤ exp (N^9) := by
    linarith only [Real.add_one_le_exp (N^9),one_le_pow₀ (n:=9) hp]
  refine (add_le_add le_rfl h₁).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, show N^9 + -(2*N^9) = -(N^9) by ring]

open QFTInfra.Foundation
open Shear (Gap Regular Good rotate gamma projection_swap)

variable {n : ℕ} {t j : Fin 3} {x : Config 2 n} {η : ℝ}

theorem choose_axis (hn : 2000 ≤ N) (h : t ≠ j) (hg : Good t j (gamma N) x)
    (θ : ℝ) : ∃ σ : Bool,
      Regular (if σ then j else t) (if σ then t else j) (gamma N) (rotate h θ x) := by
  have hp : 0 < N := by linarith only [hn]
  have hγ : 0 ≤ gamma N := by unfold gamma; positivity
  rcases hg.axis h hn θ with h₁ | h₁
  · refine ⟨false, fun i k => le_trans ?_ (h₁.1 i k)⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hγ]) (Shear.projection_nonneg ..)
  · refine ⟨true, fun i k => le_trans ?_ (h₁.1 i k)⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hγ]) (Shear.projection_nonneg ..)

theorem test_axis (h : t ≠ j) (hp : 0 < η) (hu : η ≤ 1) (hx : Gap t j η x)
    (θ : ℝ) (σ : Bool)
    (hr : Regular (if σ then j else t) (if σ then t else j) (gamma N) (rotate h θ x)) :
    Test N (if σ then j else t) (if σ then t else j) (rotate h θ x) η := by
  refine ⟨?_,hp,hu,?_,hr⟩
  · cases σ
    · exact h
    · exact h.symm
  · have hg := hx.rotate h θ
    cases σ
    · exact hg
    · intro i k hik
      change η ≤ Shear.projection j t _
      rw [projection_swap]
      exact hg i k hik

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
