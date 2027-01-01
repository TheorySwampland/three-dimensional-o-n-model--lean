module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! A norming row for the finite test moment has the same unit price on every smaller box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

namespace Posterior

open MeasureTheory Filter Finset NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Step input span)
open Actual.Reverse (Row Test normAt lift)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k n M N : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ C D ρ : ℝ}

set_option maxHeartbeats 750000


open Chain.Scale.Report.Gain.Carrier.Transport (expand_memLp)
open Meet.Correction (expand expand_apply)

def test (p : Letters A) (k n : ℕ) : Test A n →ₗ[ℝ] Lp ℝ k p.toMeasure where
  toFun f := (expand_memLp p (box n) f k).toLp _
  map_add' f g :=
    ((expand_memLp p (box n) (f+g) k).toLp_congr
      ((expand_memLp p (box n) f k).add (expand_memLp p (box n) g k))
      (by rw [← expand_apply,map_add,expand_apply,expand_apply]; exact Lp.coeFn_add _ _)).trans
        (MemLp.toLp_add _ _)
  map_smul' c f :=
    ((expand_memLp p (box n) (c • f) k).toLp_congr
      ((expand_memLp p (box n) f k).const_smul c)
      (by rw [← expand_apply,map_smul,expand_apply]; exact Lp.coeFn_smul _ _)).trans
        (MemLp.toLp_const_smul _ _)

theorem test_norm (p : Letters A) (k : ℕ) (f : Test A n) :
    ‖test p k n f‖ = normAt p k f := by
  change ‖(expand_memLp p (box n) f k).toLp _‖ = _
  rw [Lp.norm_toLp,toReal_eLpNorm]
  rfl

theorem norm_sum {I : Type} (p : Letters A) (hk : 0 < k) (u : I → Test A n) (s : Finset I) :
    normAt p k (∑ i ∈ s, u i) ≤ ∑ i ∈ s, normAt p k (u i) := by
  have : Fact (1 ≤ (k:ℝ≥0∞)) := ⟨by exact_mod_cast hk⟩
  simp only [← test_norm,map_sum]
  exact norm_sum_le _ _

theorem norm_scale (p : Letters A) (hk : 0 < k) (t : ℝ) (f : Test A n) :
    normAt p k (t • f) = |t| * normAt p k f := by
  have : Fact (1 ≤ (k:ℝ≥0∞)) := ⟨by exact_mod_cast hk⟩
  rw [← test_norm,map_smul,norm_smul,Real.norm_eq_abs,test_norm]

theorem norming (p : Letters A) (hk : 0 < k) (f : Test A n) :
    ∃ F : Row A n, Priced p k 0 1 F ∧ F f = normAt p k f := by
  have : Fact (1 ≤ (k:ℝ≥0∞)) := ⟨by exact_mod_cast hk⟩
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (test p k n f)
  refine ⟨g.toLinearMap.comp (test p k n),?_,he.trans (test_norm _ _ _)⟩
  intro N hn u
  change |g (test p k n (lift hn u))| ≤ _
  rw [← Real.norm_eq_abs,pow_zero,mul_one,one_mul]
  refine (g.le_opNorm _).trans ?_
  rw [test_norm,Reverse.normAt_lift]
  exact mul_le_of_le_one_left (Reverse.normAt_nonneg _ _ _) hg

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
