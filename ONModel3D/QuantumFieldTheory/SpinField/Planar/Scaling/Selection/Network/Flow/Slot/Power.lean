module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Specialize
import Mathlib.Tactic.Ring

/-! Scalar calculations in the stationary algebra for unweighting an observed Laurent coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ

namespace Grid

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → MvPowerSeries ι ℝ) (M : ℕ)
local notation "J" => Separated.Quotient F M
local notation "Z" => (ι → ℝ)

section

variable {R : Type} [CommRing R] [Algebra ℝ R]

private theorem unit_mul (c : ℝ) (x : R) : (c • (1:R)) * x = c • x := by
  rw [smul_mul_assoc,one_mul]

private theorem mean {a b : R} {f : Fin 2 → R} (he : ∀ i, b * f i = a) :
    (1/2 : ℝ) • (b * ∑ i, f i) = a := by
  rw [Finset.mul_sum,Fin.sum_univ_two,he,he,← two_smul ℝ,smul_smul]
  norm_num

private theorem cancel {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (r a b : R) :
    (γ⁻¹)^n • ((γ^n • r) * a + γ^n • b) = r * a + b := by
  rw [smul_mul_assoc,← smul_add,inv_pow,inv_smul_smul₀ (pow_ne_zero _ hγ.ne')]

end

theorem const_mul (c : ℝ) {f : Z → ℝ} (hf : AnalyticAt ℝ f 0) :
    sample F M (fun z => c * f z) = c • sample F M f := by
  rw [sample_mul F M (f := fun _ => c) analyticAt_const hf,sample_const]
  exact unit_mul (R := J) c _

theorem pow {f : Z → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    sample F M (fun z => f z ^ n) = (sample F M f)^n := by
  induction n with
  | zero => simp only [pow_zero,sample_const,one_smul]
  | succ n ih =>
    simp only [pow_succ]
    rw [sample_mul F M (f := fun z => f z ^ n) (hf.pow n) hf,ih]

/-- Two probes with a common coefficient recover that same coefficient
by averaging after multiplying by the reciprocal pair value. -/
theorem average {w : Z → ℝ} {f : Fin 2 → Z → ℝ} {a : J}
    (hw : AnalyticAt ℝ w 0) (hf : ∀ i, AnalyticAt ℝ (f i) 0)
    (he : ∀ i, sample F M w * sample F M (f i) = a) :
    sample F M (fun z => w z / 2 * ∑ i, f i z) = a := by
  have hr (z) : w z / 2 * ∑ i, f i z = (1/2:ℝ) * (w z * ∑ i, f i z) := by ring
  have hs := Finset.analyticAt_fun_sum Finset.univ (fun i _ => hf i)
  simp only [hr]
  rw [const_mul F M _ (f := fun z => w z * ∑ i, f i z) (hw.mul hs),
    sample_mul F M hw hs,sample_sum F M hf]
  exact mean (R := J) (b := sample F M w) (f := fun i => sample F M (f i)) he

theorem unweight {r f g : Z → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hr : AnalyticAt ℝ r 0) (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (n : ℕ) :
    (γ⁻¹)^n • (sample F M (fun z => γ*r z) ^ n * sample F M f +
      sample F M (fun z => γ^n * g z)) =
      sample F M (fun z => (r z)^n * f z + g z) := by
  have hc : AnalyticAt ℝ (fun z => γ*r z) 0 :=
    (show AnalyticAt ℝ (fun _ : Z => γ) 0 from analyticAt_const).mul hr
  rw [← pow F M hc,add F M (f := fun z => (r z)^n * f z) ((hr.pow n).mul hf) hg,
    sample_mul F M (f := fun z => (r z)^n) (hr.pow n) hf]
  simp only [mul_pow]
  rw [const_mul F M _ (f := fun z => (r z)^n) (hr.pow n),const_mul F M _ hg]
  exact cancel (R := J) hγ n _ _ _

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
