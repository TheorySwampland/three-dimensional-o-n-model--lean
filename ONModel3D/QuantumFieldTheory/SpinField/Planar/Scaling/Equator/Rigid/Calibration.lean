module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! A calibrated real covariance suffices in any chosen joint Wick
reconstruction. Shrinking tensors identifies the separated kernel, and
the scalar Wick calculation leaves its original amplitude intact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open Filter MeasureTheory Collision Projection.Inversion
open FirstZero.Ball (integrate RealWord word_limit integrate_limit exists_analytic)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ c : ℝ}

private theorem unit_word (hu : Stress.UnitCovariance μ Δ) (f : Fin 2 → RealTest) :
    RealWord μ ![0, 0] f = integrate (fun x : Config 2 2 => powerKernel Δ (x 0) (x 1)) f := by
  let G := fun p : Point 2 × Point 2 => powerKernel Δ p.1 p.2 * f 0 p.1 * f 1 p.2
  have he : (∫ x : Config 2 2, G (x 0, x 1)) = ∫ p, G p :=
    (volume_preserving_finTwoArrow (Point 2)).integral_comp' G
  have h := (hu 0 0 (f 0) (f 1)).2.2
  simp only [ite_true] at h
  simp only [RealWord, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine h.trans (he.symm.trans ?_)
  simp only [integrate, G, Fin.prod_univ_two, mul_assoc]

/-- Real calibration by multiplication by c fixes the original pair
amplitude to the reciprocal of c squared. -/
theorem scaled_pair (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (x y : Point 2) (hxy : x ≠ y) :
    c ^ 2 * K 2 ![0, 0] ![x, y] = powerKernel Δ x y := by
  let X : Config 2 2 := ![x, y]
  let G : Config 2 2 → ℝ := fun z => powerKernel Δ (z 0) (z 1)
  have hi : Function.Injective X := Matrix.injective_pair_iff_ne.mpr hxy
  have hc : ContinuousOn G {z | Function.Injective z} := by
    intro z hz
    have hn : radius (z 0 - z 1) ≠ 0 :=
      (radius_pos (sub_ne_zero.mpr (hz.ne (by decide : (0 : Fin 2) ≠ 1)))).ne'
    have hv : Continuous (fun u : Config 2 2 => radius (u 0 - u 1)) :=
      radius_continuous.comp (show Continuous (fun u : Config 2 2 => u 0 - u 1) by fun_prop)
    exact (hv.continuousAt.rpow_const (.inl hn)).continuousWithinAt
  have hl := (word_limit hm hk ![0, 0] hi Rotation.radius_tendsto (Rotation.probes_bump X)).const_mul
    (c ^ 2)
  have hr := integrate_limit hc hi Rotation.radius_tendsto (Rotation.probes_bump X)
  refine tendsto_nhds_unique_of_eventuallyEq hl hr (Eventually.of_forall fun j => ?_)
  have h := unit_word hu (Rotation.probes X j)
  rw [RealWord, mixedMoment_map_smul] at h
  exact h

theorem Calibrated.pair (hu : Calibrated μ Δ) (ha : 0 < line μ 1)
    (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (x y : Point 2) (hxy : x ≠ y) :
    K 2 ![0, 0] ![x, y] = line μ 1 * powerKernel Δ x y := by
  have h := scaled_pair hu hm hk x y hxy
  rw [inv_pow, Real.sq_sqrt ha.le] at h
  rw [← h, mul_inv_cancel_left₀ ha.ne']

/-- A calibrated cluster law gives the real-time pair in every regular
realization of any of its joint reconstructions. -/
theorem Calibrated.twoPoint (hu : Calibrated μ Δ) (ha : 0 < line μ 1)
    (hm : Reconstructs μ M W) (hw : J.Represents W) (hr : J.IsRegular)
    (had : J.adjoint 0 = 0) (hΔ : 0 ≤ Δ) (hd : Δ < 1) : TwoPoint J Δ (line μ 1) := by
  obtain ⟨K, hk, _⟩ := exists_analytic hm
  exact Rigid.twoPoint hw hr had hm.2.2.1 hk (hu.pair ha hm.1 hk) hΔ hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
