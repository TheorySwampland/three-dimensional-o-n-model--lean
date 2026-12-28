module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Step
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Tactic.Linarith

/-! The finite Taylor polynomial is a linear operator on the input
test. Taking its transpose gives the discrepancy in the continuous
dual of the fine word table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction

open Reference Reading Finset PowerSeries UniqueCFT.Report
open scoped Classical

variable {Ω : Type} [Fintype Ω] (q : Law Ω) (L x y : Ω → ℝ)

theorem response_add :
    Taylor.response q L (x+y) = Taylor.response q L x + Taylor.response q L y := by
  have he : Taylor.series q L (x+y) = Taylor.series q L x + Taylor.series q L y := by
    ext i
    simp only [map_add,Taylor.series_coeff,Pi.add_apply,add_mul,Law.mean_add]
  rw [Taylor.response,Taylor.response,Taylor.response,he,add_mul]

theorem response_smul (c : ℝ) :
    Taylor.response q L (c • x) = c • Taylor.response q L x := by
  have he : Taylor.series q L (c • x) = c • Taylor.series q L x := by
    ext i
    simp only [map_smul,Taylor.series_coeff,Pi.smul_apply,smul_eq_mul,mul_assoc,
      Law.mean_const_mul]
  rw [Taylor.response,Taylor.response,he,smul_mul_assoc]

variable {A : Type} [Fintype A] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Reading.Tests A F) {S V : Finset Site}

def expand (V : Finset Site) : ((↥V → A) → ℝ) →L[ℝ] F :=
  ∑ x : ↥V → A, (ContinuousLinearMap.proj x).smulRight (D.word V x)

theorem expand_apply (f : (↥V → A) → ℝ) : expand D V f = D.expand V f := by
  rw [expand,_root_.sum_apply]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] {p q : Letters A}
    {D} (Q : Sample D q) {b : ℕ} {K : Channel b A} (h : K.support S ⊆ V)

def predict (p : Letters A) (n : ℕ) :
    ((↥V → A) → ℝ) →L[ℝ] ((↥S → A) → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := polynomial Q h p n
    map_add' f g := by
      funext z
      simp only [polynomial,Taylor.fine,response_add,WordJet.read_add,Pi.add_apply]
    map_smul' c f := by
      funext z
      simp only [polynomial,Taylor.fine,response_smul,WordJet.read,map_smul,
        RingHom.id_apply,Pi.smul_apply,Finset.smul_sum] }

def defect (p : Letters A) (n : ℕ) (d d' : F →L[ℝ] ℝ) : ((↥V → A) → ℝ) →L[ℝ] ℝ :=
  d.comp (expand D V) - (d'.comp (expand D S)).comp (predict Q h p n)

theorem defect_apply (n : ℕ) (d d' : F →L[ℝ] ℝ) (f : (↥V → A) → ℝ) :
    defect Q h p n d d' f = d (D.expand V f) -
      d' (D.expand S (polynomial Q h p n f)) := by
  rw [defect,_root_.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,expand_apply,expand_apply]
  rfl

theorem detect (φ : (Ω → ℝ) →L[ℝ] ℝ) :
    ∃ f : Ω → ℝ, (∀ x, |f x| ≤ 1) ∧ ‖φ‖ ≤ 2*‖φ f‖ := by
  by_cases hz : φ = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  have hp : 0 < ‖φ‖ := norm_pos_iff.mpr hz
  obtain ⟨f,hf,hu⟩ := φ.exists_lt_apply_of_lt_opNorm (half_lt_self hp)
  exact ⟨f,fun x => (Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm f x).trans hf.le),by linarith only [hu]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction
