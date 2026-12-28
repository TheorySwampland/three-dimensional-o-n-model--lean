module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Definition

/-!
# Reading a compressed Gaussian table in magnetic window coordinates
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White

open Filter Matrix
open Gaussian (Table Frame)

variable {m : ℕ} {C T d : ℝ}

def Reads (A : Frame (Index r) (Fin m)) (W : Window ν C m r) (T : ℝ) : Prop :=
  ∀ σ, W.signal σ = A.mapᵀ *ᵥ signal ν T r σ

theorem read {A : Frame (Index r) (Fin m)} {W : Window ν C m r}
    (hw : Reads A W T) {q : Table (Index r) → ℝ} (hq : Gap.Report.Test q 1)
    (σ : SpinConfiguration 2) :
    W.value noise (A.filtered q) σ =
      Gaussian.smooth q (A.project (signal ν T r) σ) := by
  change Gaussian.smooth (A.filtered q) (W.signal σ) = _
  rw [hw σ, A.readout hq]
  rfl

theorem test {A : Frame (Index r) (Fin m)} {W : Window ν C m r}
    (hw : Reads A W T)
    (h : Gaussian.Fit ν.toMeasure (signal ν T r) (A.project (signal ν T r)) d)
    {q : Table (Index r) → ℝ} (hq : Gap.Report.Test q 1) :
    ∃ w : Table (Fin m) → ℝ, Gap.Report.Test w 1 ∧
      (∫ σ, |value ν T r q σ - W.value noise w σ| ∂ν.toMeasure) ≤ d := by
  classical
  refine ⟨A.filtered q,A.filtered_test hq,?_⟩
  simp only [read hw hq]
  exact (h 1 zero_le_one q hq).trans_eq (mul_one _)

theorem combine (X Y Z : Observable)
    (hX : Gap.Report.Test X 1) (hY : Gap.Report.Test Y 1) (hZ : Gap.Report.Test Z 1)
    (hx : (∫ σ, |X σ - Y σ|^2 ∂ν.toMeasure) ≤ (d/2)^2)
    (hy : (∫ σ, |Y σ - Z σ| ∂ν.toMeasure) ≤ d^2/8) :
    (∫ σ, |X σ - Z σ|^2 ∂ν.toMeasure) ≤ d^2 := by
  have hb {U : Observable} (h : Gap.Report.Test U 1) : IsBoundedObservable U :=
    ⟨h.1,1,h.2⟩
  have hi := (bounded_pow ((hb hX).sub (hb hY)) 2).integrable ν
  have hj := (((hb hY).sub (hb hZ)).integrable ν).abs
  have hk := (bounded_pow ((hb hX).sub (hb hZ)) 2).integrable ν
  have he (σ : SpinConfiguration 2) :
      |X σ - Z σ|^2 ≤ 2 * |X σ - Y σ|^2 + 4 * |Y σ-Z σ| := by
    have h₂ := (abs_sub (Y σ) (Z σ)).trans
      ((add_le_add (hY.2 σ) (hZ.2 σ)).trans_eq one_add_one_eq_two)
    have h₃ := (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le (X σ) (Y σ) (Z σ)) 2).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) 2)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (Y σ - Z σ))
    rw [show (2:ℝ)^(2-1:ℕ) = 2 by norm_num] at h₃
    linarith only [h₃,h₄]
  refine (integral_mono hk ((hi.const_mul 2).fun_add (hj.const_mul 4)) he).trans ?_
  rw [integral_add (hi.const_mul 2) (hj.const_mul 4), integral_const_mul, integral_const_mul]
  simp only [Pi.sub_apply]
  linarith only [hx,hy]

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
