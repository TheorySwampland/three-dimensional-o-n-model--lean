module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianTensor
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import NonzeroQFT.AngularVolume
import UniqueCFT.Field.SimilarityDilation

/-! Similarity of the intrinsic separated kernel and absence of a
two-point contact imply scaling of the entire vector law. The reference
probe may have unbounded support and need not be positive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical Critical.Interaction MeasureTheory NonGaussian FirstZero.Ball QFTInfra.Foundation
open Selection.Separate (read)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2} {K : Kernel 2} {n : ℕ}

/-- The change of variables in all slots supplies one volume factor
per insertion. The homogeneity relation is needed only off the diagonals. -/
theorem integrate_dilation (r : Spacing) {G : Config 2 n → ℝ}
    (hg : ∀ x : Config 2 n, Function.Injective x →
      G (r.val • x) = r.val ^ (-(n : ℝ) * Δ) * G x) (f : Fin n → RealTest) :
    integrate G (Dilation.probe r ∘ f) = (r.val ^ (Δ - 3)) ^ n * integrate G f := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  let F (x : Config 2 n) := G x * ∏ i, f i (x i)
  have he : (∫ x, F (r.val • x)) =
      r.val ^ (-(n : ℝ) * Δ) * integrate G (Dilation.probe r ∘ f) := by
    rw [integrate, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_injective_config n] with x hx
    dsimp only [F]
    rw [hg x hx, mul_assoc]
    rfl
  rw [Measure.integral_comp_smul_of_nonneg volume F r.val (hR := r.property.le),
    smul_eq_mul] at he
  have h₀ := pow_ne_zero n (Real.rpow_pos_of_pos r.property (Δ - 3)).ne'
  apply mul_left_cancel₀ (inv_ne_zero h₀)
  rw [inv_mul_cancel_left₀ h₀, UniqueCFT.dilation_weight r.property Δ n,
    mul_comm (r.val ^ (-(n : ℝ) * Δ)), mul_assoc, ← he,
    mul_inv_cancel_left₀ (pow_ne_zero _ r.property.ne')]
  rfl

private theorem probe_compact (r : Spacing) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(Dilation.probe r f) :=
  hf.comp_homeomorph (Dilation.space r).toHomeomorph

private theorem probe_separate (r : Spacing) {f : Fin n → RealTest} (hf : Separate f) :
    Separate (Dilation.probe r ∘ f) := by
  intro i j hij
  let e := (Dilation.space r).toHomeomorph
  change Disjoint (tsupport (⇑(f i) ∘ e)) (tsupport (⇑(f j) ∘ e))
  rw [tsupport_comp_eq_preimage, tsupport_comp_eq_preimage]
  exact Disjoint.preimage e (hf hij)

theorem read_dilation (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (hs : ∀ (k : ℕ) (l : Fin k → Fin 2) (x : Config 2 k), Function.Injective x →
      ∀ r : Spacing, K k l (r.val • x) = r.val ^ (-(k : ℝ) * Δ) * K k l x)
    (r : Spacing) (i : Selection.Separate.Test) :
    RealWord μ i.l (Dilation.probe r ∘ i.f) = (r.val ^ (Δ - 3)) ^ i.n * read i μ := by
  unfold Selection.Separate.read
  rw [reading hm hk i.l i.f i.compact i.separate,
    reading hm hk i.l (Dilation.probe r ∘ i.f) (fun j => probe_compact r (i.compact j)) (probe_separate r i.separate)]
  exact integrate_dilation r (fun x hx => hs _ _ x hx r) _

private theorem variance_continuous (hm : RepresentsMoments μ M) :
    Continuous (fun f : RealTest => ∫ ω, (ω (componentTest 0 f)) ^ 2 ∂μ.toMeasure) := by
  have hc := (OrderedPhase.Flat.continuous_component_moment hm (fun _ : Fin 2 => 0)).comp
    (show Continuous (fun f : RealTest => fun _ : Fin 2 => f) from continuous_pi fun _ => continuous_id)
  simpa only [Function.comp_def, mixedMoment, Fin.prod_const] using hc

/-- A compact-window two-point formula suffices for every Schwartz
probe by continuity of the moment family. -/
theorem probe_variance (hm : RepresentsMoments μ M)
    (hv : (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1)
    {G : Config 2 2 → ℝ}
    (hg : ∀ (x : Config 2 2), Function.Injective x → ∀ r : Spacing,
      G (r.val • x) = r.val ^ (-(2 : ℝ) * Δ) * G x)
    (hn : ∀ f : RealTest, HasCompactSupport ⇑f →
      (∫ ω, (ω (componentTest 0 f)) ^ 2 ∂μ.toMeasure) = integrate G (fun _ => f))
    (r : Spacing) :
    (∫ ω, (ω (componentTest 0 (Dilation.probe r p))) ^ 2 ∂μ.toMeasure) = (r.val ^ (Δ - 3)) ^ 2 := by
  let V (f : RealTest) := ∫ ω, (ω (componentTest 0 f)) ^ 2 ∂μ.toMeasure
  have hc : Continuous V := variance_continuous hm
  have hd : Continuous (Dilation.probe r) :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Dilation.space r)).continuous
  have he : V ∘ Dilation.probe r = fun f => (r.val ^ (Δ - 3)) ^ 2 * V f := by
    refine Continuous.ext_on SchwartzMap.dense_hasCompactSupport
      (hc.comp hd) (continuous_const.mul hc) ?_
    intro f hf
    dsimp only [Function.comp_apply, V]
    rw [hn _ (probe_compact r hf), hn f hf]
    exact integrate_dilation r (fun x hx => by simpa using hg x hx r) (fun _ => f)
  simpa only [Function.comp_apply, V, hv, mul_one] using congrFun he p

/-- Homogeneity of the intrinsic separated kernel, together with a
single-color two-point formula permitting overlap, gives the field law. -/
theorem scales_of_kernel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)
    (hs : ∀ (k : ℕ) (l : Fin k → Fin 2) (x : Config 2 k), Function.Injective x →
      ∀ r : Spacing, Magnetic.kernel μ k l (r.val • x) =
        r.val ^ (-(k : ℝ) * Δ) * Magnetic.kernel μ k l x)
    (hn : ∀ f : RealTest, HasCompactSupport ⇑f →
      (∫ ω, (ω (componentTest 0 f)) ^ 2 ∂μ.toMeasure) =
        integrate (Magnetic.kernel μ 2 ![0, 0]) (fun _ => f)) :
    Scales μ Δ := by
  obtain ⟨_, _, hM, hK, _⟩ := Magnetic.reconstructs hν hS hp hμ
  refine scales_of_separated hν hS hp hμ ?_ (read_dilation hM.1 hK hs)
  exact probe_variance hM.1 (cluster_unit hν hS hp hμ).2
    (fun x hx r => by simpa using! hs 2 ![0, 0] x hx r) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
