module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeFamily
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialShift
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.ShiftDerivativeLimit

/-! Translation of a joint test by any real vector. At every scale the lattice site
nearest to the vector translates the field exactly, and the error of the test is null
in the limit. Limiting moments are therefore stationary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (shiftProbe shiftProbe_apply latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- A lattice translation of the configuration translates the test. -/
theorem jointField_translate (v y : SpinSpace N) (r : Scale) (a : Site) (w : Test)
    (σ : SpinConfiguration N) :
    jointField β T v y r w (fun z => σ (a + z)) =
      jointField β T v y r (shift (samplePoint r a) w) σ := by
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg (r.val ^ (-(3:ℝ)/2) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← (Equiv.addLeft a).tsum_eq fun x : Site =>
      shift (samplePoint r a) w (some i) (bondPoint r i x) * current β T i x σ]
    refine tsum_congr fun x => ?_
    rw [Ward.current_shift, shift_apply]
    refine congrArg (fun z => w (some i) z * current β T i (a + x) σ) ?_
    rw [bondPoint, bondPoint, Equiv.coe_addLeft, samplePoint_add]
    abel
  · have h := fluctuation_shift v r σ (-a) (directionTest y (w none))
    rw [neg_neg] at h
    refine h.symm.trans (congrArg _ ?_)
    ext z : 1
    have hs : samplePoint r (-a) = -samplePoint r a := by
      funext i
      simp [samplePoint, neg_div]
    rw [spatialShift_apply, directionTest_apply, directionTest_apply, hs, ← sub_eq_add_neg]
    rfl

/-- The joint field of tests which tend to zero has vanishing mean square. -/
theorem tendsto_joint_sq (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (y : SpinSpace N)
    {w : Scale → Test} (hw : ∀ r, Compact (w r))
    (h : ∀ a, Tendsto (fun r => sampleNorm (w r a)) atTop (𝓝 0)) :
    Tendsto (fun r => ∫ σ, jointField β T (magnetization ν) y r (w r) σ ^ 2 ∂ν.toMeasure)
      atTop (𝓝 0) := by
  obtain ⟨C,_,H⟩ := exists_joint_sq_bound hβ hν hT y
  have h1 := (tendsto_finsetSum Finset.univ fun a _ => (h a).pow 2).const_mul C
  simp only [zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero] at h1
  refine squeeze_zero' (.of_forall fun r => integral_nonneg fun σ => sq_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop (⟨1, zero_lt_one⟩ : Scale)] with r hr
  exact H r hr (w r) (hw r)

/-- The lattice site nearest to a real vector. -/
def siteAt (x : Point 2) (r : Scale) : Site := translationSite r.val⁻¹ x

theorem norm_siteAt_le (x : Point 2) (r : Scale) :
    ‖samplePoint r (siteAt x r) - x‖ ≤ r.val⁻¹ := by
  rw [samplePoint_eq_latticePoint]
  exact norm_latticePoint_translationSite_sub_le (inv_pos.mpr r.property) x

theorem tendsto_inv_scale : Tendsto (fun r : Scale => r.val⁻¹) atTop (𝓝 0) :=
  (tendsto_Ioi_atTop.mp tendsto_id).inv_tendsto_atTop

theorem tendsto_siteAt (x : Point 2) :
    Tendsto (fun r => samplePoint r (siteAt x r)) atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (norm_siteAt_le x) tendsto_inv_scale)

theorem tendsto_shiftProbe (f : RealTest) (x : Point 2) :
    Tendsto (fun z => sampleNorm (shiftProbe z f - shiftProbe x f)) (𝓝 x) (𝓝 0) := by
  have h1 : Tendsto (fun z => shiftProbe z f) (𝓝 x) (𝓝 (shiftProbe x f)) := by
    have h := ((Wick.continuous_real_shift f).comp continuous_neg).tendsto x
    simp only [Function.comp_def, neg_neg] at h
    exact h
  have h2 := (continuous_sampleNorm.tendsto 0).comp (tendsto_sub_nhds_zero_iff.mpr h1)
  rw [map_zero] at h2
  exact h2

/-- Translation by the lattice site nearest to a vector, at every scale. -/
def translateBy (hν : IsPhase β ν) (x : Point 2) : tempered ν →+* tempered ν :=
  pull (fun r z => siteAt x r + z) fun r => hν.stationary (siteAt x r)

variable (hβ : 0 < β) (hν : IsPhase β ν) (hJ : HasCurrentMoments β ν T) (hT : T.adjoint = -T)
  (y : SpinSpace N)

include hT in
theorem translateBy_sub_mem (x : Point 2) {w : Test} (hw : Compact w) :
    translateBy hν x (fieldMap hβ hν hJ y w) - fieldMap hβ hν hJ y (shift x w) ∈ nullIdeal ν := by
  have hc (z : Point 2) : Compact (shift z w) := fun a =>
    (hw a).comp_homeomorph (Homeomorph.subRight z)
  refine (tendsto_joint_sq hβ hν hT y
    (w := fun r => shift (samplePoint r (siteAt x r)) w - shift x w)
    (fun r a => (hc _ a).sub (hc _ a)) fun a => ?_).congr fun r => ?_
  · exact (tendsto_shiftProbe (w a) x).comp (tendsto_siteAt x)
  · refine integral_congr_ae (.of_forall fun σ => congrArg (· ^ 2) ?_)
    refine ((jointLinear β T (magnetization ν) y r σ).map_sub _ _).trans ?_
    exact congrArg (· - _) (jointField_translate _ y r _ w σ).symm

variable (U : Ultrafilter Scale) (hU : (U : Filter Scale) ≤ atTop)

include hT in
theorem mean_stationary (x : Point 2) {ι : Type} (s : Finset ι) (v : ι → Test)
    (hv : ∀ i, Compact (v i)) :
    mean U hU (∏ i ∈ s, fieldMap hβ hν hJ y (shift x (v i))) =
      mean U hU (∏ i ∈ s, fieldMap hβ hν hJ y (v i)) := by
  rw [← mean_pull U hU _ _ (∏ i ∈ s, fieldMap hβ hν hJ y (v i))]
  refine (mean_eq_of_null U hU ?_).symm
  have h := prod_sub_mem s fun i _ => translateBy_sub_mem hβ hν hJ hT y x (hv i)
  rwa [← map_prod] at h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
