module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Dimension
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Calibration
import NonzeroQFT.AngularVolume

/-!
# Rigidity for a single calibrated cluster law

The intrinsic kernel is defined by separated readings. Calibration
also controls the overlapping two-point reading, so the homogeneity
of the separated words determines the dilation of the entire law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open Filter MeasureTheory FirstZero.Ball Rigid NonGaussian Orbit Inversion
open UniqueCFT.Modular
open ConformalFieldTheory.Ward (RealTime)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Pointwise

variable {μ : FieldLaw 2} {B : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {Δ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem intrinsic (hm : Reconstructs μ B W) :
    RepresentsSeparated B (Magnetic.kernel μ) ∧ Analytic (Magnetic.kernel μ) := by
  obtain ⟨K, hk, ha⟩ := exists_analytic hm
  exact ⟨Magnetic.represents hm.1 hk, Magnetic.analytic hm.1 hk ha⟩

theorem higher (hm : Reconstructs μ B W)
    (h : ∀ n, 4 ≤ n → Even n → ∀ l, RealTime Δ (W n l)) : Higher μ Δ := by
  obtain ⟨hk, ha⟩ := intrinsic hm
  exact fun n hn he l _ hx r =>
    homogeneous hm hk ha l ((h n hn he l).germ hm.2.2.1 hk) hx r.property

theorem variance (hm : Reconstructs μ B W) (hu : Calibrated μ Δ) (ha : 0 < line μ 1)
    (f : RealTest) :
    (∫ ω, (ω (componentTest 0 f)) ^ 2 ∂μ.toMeasure) =
      integrate (Magnetic.kernel μ 2 ![0, 0]) (fun _ => f) := by
  have hv := Rigid.unit_word hu (fun _ => f)
  rw [RealWord, mixedMoment_map_smul, inv_pow, Real.sq_sqrt ha.le] at hv
  have he := congrArg (fun z => line μ 1 * z) hv
  rw [mul_inv_cancel_left₀ ha.ne'] at he
  simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← sq] at he
  refine he.trans ?_
  unfold integrate
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_injective_config 2] with x hx
  have hh : (![x 0, x 1] : Config 2 2) = x := by funext i; fin_cases i <;> rfl
  have hp := hu.pair ha hm.1 (intrinsic hm).1 _ _ (hx.ne (by decide : (0:Fin 2) ≠ 1))
  rw [hh] at hp
  rw [hp, mul_assoc]

theorem fixed_of_realTime (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hm : Reconstructs μ B W)
    (hu : Calibrated μ Δ) (ha : 0 < line μ 1) (h : ∀ n l, RealTime Δ (W n l)) :
    Scales μ Δ ∧ Law.dimension p μ = Δ ∧ (∀ t, timeAct p t μ = μ) ∧
      Conformal (Magnetic.kernel μ) Δ := by
  obtain ⟨hk, han⟩ := intrinsic hm
  have hs : Scales μ Δ :=
    Law.scales_of_kernel hν hS hp hμ
      (fun n l _ hx r => homogeneous hm hk han l ((h n l).germ hm.2.2.1 hk) hx r.property)
      (fun f _ => variance hm hu ha f)
  exact ⟨hs, Law.dimension_eq hν hS hp hμ hs, (fixed_iff_scales hν hS hp hμ).mpr ⟨_, hs⟩,
    conformal_of_realTime hm hk han h⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {G : Set (E →L[ℂ] E)}

theorem fixed_of_comparison (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hm : Reconstructs μ B W)
    (hu : Calibrated μ Δ) (ha : 0 < line μ 1) (hΔ : 0 ≤ Δ) (hd : Δ < 1)
    (hw : J.Represents W) (hr : J.IsRegular) (had : J.adjoint 0 = 0)
    (hM : Cyclic M J.vacuum.val) (hM' : Cyclic M.commutant J.vacuum.val)
    (hpulse : Pulses J M region) (he : Exchange J M region)
    (hg : (M : Set (E →L[ℂ] E)) ⊆ G.centralizer.centralizer)
    (hx : ∀ a ∈ Submonoid.closure (G ∪ star G), Expands J region a)
    (h : NoGain J region region (Submodule.span ℝ (trials J region) : Set E)) :
    Scales μ Δ ∧ Law.dimension p μ = Δ ∧ (∀ t, timeAct p t μ = μ) ∧
      Conformal (Magnetic.kernel μ) Δ :=
  fixed_of_realTime hν hS hp hμ hm hu ha fun _ =>
    realTime_of_calibrated hM hM' hpulse he hw hr had hm hu ha hΔ hd hg hx h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
