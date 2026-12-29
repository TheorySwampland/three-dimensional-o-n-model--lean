module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Face
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The filtered chart has a known exponential rate at zero rapidity and a positive real trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp.Rapidity

open Set Filter MeasureTheory
open Stress.Fixed.Construction.Mesh.Rotation

variable {R s : ℝ} {K H : Type*} [TopologicalSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (D : Cone.Modes K 3 R)

/-- Positive energy after a real boost. -/
def boosted (a : ℝ) : C(K,ℝ) :=
  ⟨fun u => D.energy u * Real.cosh a - D.px u * Real.sinh a,by fun_prop⟩

def retained (k : ℝ) (N : ℕ) (z w : ℂ) : C(K,ℂ) :=
  ⟨fun u => (screen D k u : ℂ) * symbol D 0 N z w u,by fun_prop⟩

theorem retained_real (hR : 1 ≤ R) (k : ℝ) (N : ℕ) (a : ℝ) :
    retained D k N (cosine a) (sine a) = weight (screen D k) (boosted D a) N := by
  apply ContinuousMap.ext
  intro u
  simp only [retained,weight,ContinuousMap.coe_mk,symbol_apply D hR,boosted,cosine,sine,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_cosh,Complex.ofReal_sinh,
    Nat.cast_zero,sub_zero]
  congr 2
  ring_nf
  simp [Complex.I_sq]

variable [CompactSpace K]

theorem retained_bound (hR : 1 ≤ R) (hs : 1+3*R^(-(1/2:ℝ)) ≤ s)
    {ε : ℝ} (he : ε < 1) (k : ℝ) (N : ℕ) {z w : ℂ}
    (h : (1-ε)*s ≤ z.re - s*|w.im|) :
    ‖retained D k N z w‖ ≤ Real.exp (-(N:ℝ)*((1-ε)*k)) := by
  refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun u => ?_
  change ‖(screen D k u:ℂ) * symbol D 0 N z w u‖ ≤ _
  obtain ⟨hu,hv⟩ := screen_bound D k u
  rcases hu.eq_or_lt with h₀ | h₀
  · rw [← h₀,Complex.ofReal_zero,zero_mul,norm_zero]
    exact (Real.exp_pos _).le
  have hk := (screen_pos D k u).mp h₀
  have hp : (1-ε)*k ≤ z.re*D.energy u + w.im*D.px u := calc
    _ ≤ (1-ε)*(s*D.energy u) := mul_le_mul_of_nonneg_left
      (hk.le.trans (component D hs u).2) (sub_nonneg.mpr he.le)
    _ ≤ (z.re - s*|w.im|)*D.energy u := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (D.lowP u).1
    _ ≤ _ := price D hs z w u
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₀]
  refine (mul_le_of_le_one_left (norm_nonneg _) hv).trans ?_
  rw [symbol_norm D hR,Nat.cast_zero,zero_mul,zero_sub,← neg_mul,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr (Nat.cast_nonneg _))

end Sharp.Rapidity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
