module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIHolomorphicSmearing
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEquation621WeightedDensityDistributionBound
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIReducedBVTComparison

/-! The ordered-gap kernel of os/time.md, after the polynomial
estimate following (1). Time and spatial variables are differences,
in the order of the fixed component word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterVI MeasureTheory Filter
open scoped Topology

structure TimeKernel (k : ℕ) (C : ℝ) (r : ℕ) where
  complex : OSIITimeGapSpace k → Section43SpatialSpace 2 k → ℂ
  continuous : ContinuousOn (fun p : OSIITimeGapSpace k × Section43SpatialSpace 2 k =>
    complex p.1 p.2) (osiiTimeRightHalfPlane k ×ˢ Set.univ)
  holomorphic : ∀ y, DifferentiableOn ℂ (fun z => complex z y) (osiiTimeRightHalfPlane k)
  bound : ∀ z ∈ osiiTimeRightHalfPlane k, ∀ y,
    ‖complex z y‖ ≤ C * 3^(r*k*k) * (1+‖z‖)^(k+1) *
      (1+(osiiTimeBoundaryDistance k z)⁻¹)^(2*(k+1))

namespace TimeKernel

variable {k r : ℕ} {C : ℝ} (K : TimeKernel k C r) {z : OSIITimeGapSpace k}

def majorant (k : ℕ) (C : ℝ) (r : ℕ) (z : OSIITimeGapSpace k) :=
  C * 3^(r*k*k) * (1+‖z‖)^(k+1) * (1+(osiiTimeBoundaryDistance k z)⁻¹)^(2*(k+1))

theorem continuous_majorant (k : ℕ) (C : ℝ) (r : ℕ) :
    ContinuousOn (majorant k C r) (osiiTimeRightHalfPlane k) := by
  by_cases hk : k = 0
  · subst k
    have h : majorant 0 C r = fun _ => majorant 0 C r 0 :=
      funext fun z => congrArg _ (Subsingleton.elim z 0)
    rw [h]
    exact continuousOn_const
  have ht : Continuous (osiiTimeBoundaryDistance k) :=
    (Metric.continuous_infDist_pt _).comp
      (continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i))
  have hi := ht.continuousOn.inv₀
    (fun _ hz => (osiiTimeBoundaryDistance_pos (Nat.pos_of_ne_zero hk) hz).ne')
  exact (continuousOn_const.mul ((continuousOn_const.add continuous_norm.continuousOn).pow _)).mul
    ((continuousOn_const.add hi).pow _)

theorem continuous_spatial (hz : z ∈ osiiTimeRightHalfPlane k) : Continuous (K.complex z) :=
  continuousOn_univ.mp (K.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun y _ => ⟨hz,Set.mem_univ y⟩))

theorem integrable (hz : z ∈ osiiTimeRightHalfPlane k)
    (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ) :
    Integrable (fun y => K.complex z y * χ y) :=
  χ.integrable.bdd_mul (K.continuous_spatial hz).aestronglyMeasurable
    (Eventually.of_forall (K.bound z hz))

theorem holomorphic_integral (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ) :
    DifferentiableOn ℂ (fun z => ∫ y, K.complex z y * χ y) (osiiTimeRightHalfPlane k) := by
  apply differentiableOn_integral_of_compact_domination volume (isOpen_osiiTimeRightHalfPlane k)
    (fun z y => K.complex z y * χ y)
    (K.continuous.mul (χ.continuous.comp continuous_snd).continuousOn)
    (fun y => (K.holomorphic y).mul_const (χ y))
  intro U hU hs
  obtain ⟨A,hA⟩ := hU.exists_bound_of_continuousOn ((continuous_majorant k C r).mono hs)
  refine ⟨fun y => A * ‖χ y‖,χ.integrable.norm.const_mul A,fun w hw y => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((K.bound w (hs hw) y).trans ((le_abs_self _).trans (hA w hw))) (norm_nonneg _)

end TimeKernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
