module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Logarithm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Ancestor

/-! Add the logarithm of the exterior density as a single distinguished index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Critical Reference PowerSeries Finset WordJet
open Magnetic.Word.Survey (Sheet LocalDensity)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] {q : Letters A}
    {N k r : ℕ} {K : ℝ} {W : Sheet N A → Direction}
    {P : ↥(box N) → Sheet N A → Direction}

def term (W : Sheet N A → Direction) (P : ↥(box N) → Sheet N A → Direction) :
    Option ↥(box N) → Sheet N A → Direction
  | none => fun y => logarithm (W y)
  | some i => P i

theorem density_eq (h : LocalDensity q k N r K W P) (y : Sheet N A) :
    Shield.density univ (term W P) y = W y * Shield.density univ P y := by
  have hz : constantCoeff (∑ i, P i y) = 0 := by
    rw [map_sum]
    exact sum_eq_zero (fun i hi => h.localTerms.zero i hi y (mem_univ _))
  rw [Shield.density,Fintype.sum_option]
  simp only [term,Shield.tilt_add (log_zero _) hz,tilt_log (h.one y)]
  rfl

def fee (k : ℕ) (K : ℝ) := bill k^(k*(k*4)) * K

theorem fee_ge (k : ℕ) (hK : 1 ≤ K) : K ≤ fee k K := by
  apply le_mul_of_one_le_left (zero_le_one.trans hK)
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem order_ge (k : ℕ) : k ≤ order k := by unfold order; omega

theorem cost_local (f : Direction) (k : ℕ) :
    (1 + testNorm k 1 f)^(k*(k*4)) ≤
      (1 + testNorm (order k) 1 f)^((order k)*(order k*4)) := by
  have h : 1 ≤ 1 + testNorm (order k) 1 f := le_add_of_nonneg_right (apply_nonneg _ _)
  exact (pow_le_pow_left₀ (add_nonneg zero_le_one (apply_nonneg _ _))
    (add_le_add le_rfl (norm_increase (order_ge k) f)) _).trans
      (pow_le_pow_right₀ h (Nat.mul_le_mul (order_ge k) (Nat.mul_le_mul_right _ (order_ge k))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
