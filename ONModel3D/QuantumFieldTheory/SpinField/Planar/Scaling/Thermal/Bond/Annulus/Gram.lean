module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Estimate

/-! The two boundary estimates are equivalent to inequalities for
three scalar pairings. Each pairing resamples just one of its two
observables in the original finite ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace

def copyPair (ν : State) (R : ℝ) (Y G : Observable) : ℝ :=
  ∫ σ, Y σ * resample betaChi (ball R) G σ ∂ν.toMeasure

/-- The second inequality is a Gram determinant bound. Multiplication
by the heat entry avoids dividing by a small lattice correlation. -/
def Gram (ν : State) (a : ℝ) (n : ℕ) (Y : Observable) (B δ : ℝ) : Prop :=
  let R := width a n
  let U := Unit.U ν 0
  let A := copyPair ν R Y Y
  A ≤ B^2 ∧ (A - δ^2) * copyPair ν R U U ≤ copyPair ν R U Y ^ 2

variable {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}
    {a b B δ : ℝ} {W : Test} {n : ℕ}

theorem copyPair_heat (hν : IsFreeBoundaryState betaChi ν) (ha : 1 < width a n) :
    copyPair ν (width a n) (Unit.U ν 0) (Unit.U ν 0) = D ν (width a n)^2 := by
  have he := (boundary_bond ν ha).heat hν
  change ⟪P ν (width a n) 0,P ν (width a n) 0⟫_ℝ = _ at he
  rw [real_inner_self_eq_norm_sq] at he
  simpa only [wall_origin,copyPair,D] using he.symm

theorem gram_iff (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n)
    (hb : 0 < b) (ha : 4*b < a) (hW : Annular b W) (hr : 1 < width a n) :
    Gram ν a n (sample ν hS f (reciprocal n hn) W) B δ ↔
      Control ν a n (sample ν hS f (reciprocal n hn) W) B δ := by
  let x := window ν hS f n hn a W
  let y := P ν (width a n) 0
  let Y := sample ν hS f (reciprocal n hn) W
  have hg := boundary_response (ν := ν) (hS := hS) (f := f) hn hb ha hW
  have he : copyPair ν (width a n) Y Y = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (hg.window hν hS f hn W).symm
  have hm : copyPair ν (width a n) (Unit.U ν 0) Y = ⟪y,x⟫_ℝ :=
    (hg.heat hν).symm
  have hy : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (D_pos hν _)
  have hs (c : ℝ) : ‖x - c • y‖ ^ 2 * ‖y‖ ^ 2 =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪y,x⟫_ℝ ^ 2 + (c * ‖y‖ ^ 2 - ⟪y,x⟫_ℝ)^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x y,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
    ring
  change Gram ν a n Y B δ ↔ _
  simp only [Gram,he,hm,copyPair_heat hν hr]
  change (‖x‖ ^ 2 ≤ B ^ 2 ∧ (‖x‖ ^ 2 - δ ^ 2) * ‖y‖ ^ 2 ≤ ⟪y,x⟫_ℝ ^ 2) ↔ _
  constructor
  · rintro ⟨hx,hd⟩ G hG
    let g := ContinuousMap.toLp 2 ν.toMeasure ℝ G
    have bound (w : Vector ν) {t : ℝ} (hw : ‖w‖ ^ 2 ≤ t ^ 2) :
        ⟪w,g⟫_ℝ ^ 2 ≤ t^2 * ‖g‖^2 := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w g) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    rw [← hG.window hν hS f hn W, ← hG.heat hν, second]
    refine ⟨bound _ hx,fun hz => ?_⟩
    let c := ⟪y,x⟫_ℝ / ‖y‖ ^ 2
    have hres : ‖x - c • y‖ ^ 2 ≤ δ ^ 2 := by
      apply le_of_mul_le_mul_right _ hy
      rw [hs,show c * ‖y‖ ^ 2 = ⟪y,x⟫_ℝ from div_mul_cancel₀ _ hy.ne',sub_self]
      linarith only [hd]
    have ht := bound _ hres
    change ⟪y,g⟫_ℝ = 0 at hz
    rw [inner_sub_left,real_inner_smul_left,hz,mul_zero,sub_zero] at ht
    exact ht
  intro H
  obtain ⟨c,hc⟩ := H.residual hν hb ha hW hr
  refine ⟨H.norm hν hb ha hW,?_⟩
  have hh := mul_le_mul_of_nonneg_right hc hy.le
  change ‖x - c • y‖ ^ 2 * ‖y‖ ^ 2 ≤ _ at hh
  rw [hs] at hh
  linarith only [hh,sq_nonneg (c * ‖y‖ ^ 2 - ⟪y,x⟫_ℝ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
