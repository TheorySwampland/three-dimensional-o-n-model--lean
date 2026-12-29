module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span.Compose
import Mathlib.Tactic.Ring

/-! Reflected contractions persist through time concatenation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Plane (Whole step step_norm)
open scoped ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
  {A B : Whole ν →L[ℂ] Whole ν} {b : Bool} {j : Fin 3} {c : ℤ} {n m : ℕ}

structure TestedSpan (hν : IsFreeBoundaryState betaChi ν) (b : Bool) (j : Fin 3) (c : ℤ) (n : ℕ)
    (A : Whole ν →L[ℂ] Whole ν) extends Span hν n A where
  side : Measurable[observed 2 (half b j c)] value
  reflected : ∃ C : Whole ν →L[ℂ] Whole ν, ‖C‖ ≤ 1 ∧ ∃ Q : Span hν n C,
    ∀ σ, Q.value σ = value σ * conj (value (reflection j c σ))

def Tested.toTestedSpan (a : Tested hν b j c A) : TestedSpan hν b j c 0 A where
  toSpan := a.toBlock.toSpan
  side := a.side
  reflected := by
    obtain ⟨C,hC,Q,hQ⟩ := a.reflected
    exact ⟨C,hC,Q.toSpan,hQ⟩

private theorem step_bound (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) : ‖(step hν)^k‖ ≤ 1 := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ]
    change ‖((step hν)^k).comp (step hν)‖ ≤ 1
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (step_norm hν))).trans ih

private theorem comp_bound {C D : Whole ν →L[ℂ] Whole ν} (hC : ‖C‖ ≤ 1) (hD : ‖D‖ ≤ 1) :
    ‖C.comp D‖ ≤ 1 := ((ContinuousLinearMap.opNorm_comp_le C D).trans
      (mul_le_of_le_one_right (norm_nonneg _) hD)).trans hC

def TestedSpan.comp (hj : j ≠ 0) (a : TestedSpan hν b j c n A) (d : TestedSpan hν b j c m B)
    {k : ℕ} (hk : 0 < k) : TestedSpan hν b j c (n+2*k+m) (A * step hν ^ k * B) where
  toSpan := a.toSpan.comp d.toSpan hk
  side := a.side.mul (translate_side hj _ d.side)
  reflected := by
    obtain ⟨C,hC,Q,hQ⟩ := a.reflected
    obtain ⟨D,hD,R,hR⟩ := d.reflected
    refine ⟨C * step hν ^ k * D,comp_bound (comp_bound hC (step_bound hν k)) hD,Q.comp R hk,?_⟩
    intro σ
    simp only [Span.comp_value,translate,Function.comp_apply,hQ,hR,map_mul,shift_reflection hj]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end
