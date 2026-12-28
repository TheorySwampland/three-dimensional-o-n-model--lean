module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Fourier
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-!
# Compressing noisy tests with a fixed covariance complement
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

open Matrix

variable {J K : Type} [Fintype J] [Fintype K]
    {f : Table I → ℝ} {M : ℝ}

def trim (A : Matrix I J ℝ) (B : Matrix I K ℝ)
    (f : Table I → ℝ) (x : Table J) : ℝ :=
  ∫ y, f (fuse A B (x,y)) ∂law K

omit [Fintype I] in
theorem trim_test (A : Matrix I J ℝ) (B : Matrix I K ℝ) (hf : Test f M) :
    Test (trim A B f) M := by
  have hm := hf.comp (measurable_fuse A B)
  exact ⟨(hm.1.stronglyMeasurable.integral_prod_right' (ν := law K)).measurable,
    fun _ => (hm.comp (measurable_const.prodMk measurable_id)).mean (law K)⟩

variable [DecidableEq I] {A : Matrix I J ℝ} {B : Matrix I K ℝ}

theorem trim_integral (h : A * Aᵀ + B * Bᵀ = 1) (hf : Test f M) :
    (∫ x, trim A B f x ∂law J) = ∫ y, f y ∂law I := by
  have hp := fuse_preserving A B h
  have hi := (hf.comp hp.measurable).integrable ((law J).prod (law K))
  have he := integral_map hp.aemeasurable hf.1.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact (integral_prod _ hi).symm.trans he.symm

theorem trim_contract (h : A * Aᵀ + B * Bᵀ = 1) (hf : Test f M) :
    Flow.energy (law J) (trim A B f) ≤ Flow.energy (law I) f := by
  have hg := Flow.square hf
  refine (integral_mono ((Flow.square (trim_test A B hf)).integrable (law J))
    ((trim_test A B hg).integrable (law J)) ?_).trans_eq (trim_integral h hg)
  intro x
  have hq := (hf.comp (measurable_fuse A B)).comp
    ((measurable_const (a := x)).prodMk measurable_id)
  exact StatisticalMechanics.Stiffness.Stem.sq_integral_le (MemLp.of_bound
    hq.1.aestronglyMeasurable M (.of_forall fun y => (Real.norm_eq_abs _).le.trans (hq.2 y)))

theorem smooth_trim (h : A * Aᵀ + B * Bᵀ = 1) (hf : Test f M) (v : Table J) :
    smooth (trim A B f) v = smooth f (A *ᵥ v) := by
  let g (z : Table I) := f (z + A *ᵥ v)
  have hg : Test g M := hf.comp (measurable_id.add measurable_const)
  have he (x : Table J) (y : Table K) :
      g (fuse A B (x,y)) = f (fuse A B (x+v,y)) := by
    apply congrArg f
    simp only [fuse, mulVec_add, add_right_comm]
  have hh := trim_integral h hg
  unfold trim at hh
  simp_rw [he] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
