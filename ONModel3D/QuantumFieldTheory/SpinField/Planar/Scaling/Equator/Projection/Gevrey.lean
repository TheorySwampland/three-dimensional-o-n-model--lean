module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-!
# Moving time derivatives onto the averaging profile

Only the one-dimensional profile requires derivative estimates.
The unsmoothed spacetime window is an arbitrary real compact test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey

open Critical QFTInfra.Foundation Filter MeasureTheory
open Smear (average)
open UniqueCFT.Diamond (time)
open scoped ContDiff Topology

variable {ρ : ℝ → ℝ} {t : ℝ}

def timeJet : ℕ → (Point 2 → ℝ) → Point 2 → ℝ
  | 0, f => f
  | n+1, f => fun x => fderiv ℝ (timeJet n f) x time

theorem profile_smooth (hs : ContDiff ℝ ∞ ρ) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n ρ) := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem profile_support (ρ : ℝ → ℝ) (n : ℕ) : tsupport (iteratedDeriv n ρ) ⊆ tsupport ρ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem average_smooth (hc : HasCompactSupport ρ) (hs : ContDiff ℝ ∞ ρ)
    (f : RealTest) (t : ℝ) : ContDiff ℝ ∞ (average ρ f t) :=
  (Smear.smooth hc hs f).comp (contDiff_const.prodMk contDiff_id)

private theorem time_average (hc : HasCompactSupport ρ) (hs : ContDiff ℝ ∞ ρ)
    (f : RealTest) (t : ℝ) (x : Point 2) :
    fderiv ℝ (average ρ f t) x time =
      ∫ y, ρ y * fderiv ℝ f (x - (t*y) • time) time := by
  let F := fun (z : Point 2) (y : ℝ) => ρ y * f (z - (t*y) • time)
  have hs' : ContDiff ℝ 1 F.uncurry :=
    ((hs.of_le (by simp)).comp contDiff_snd).mul ((f.smooth 1).comp
      (show ContDiff ℝ 1 (fun p : Point 2 × ℝ => p.1 - (t*p.2) • time) by fun_prop))
  have hd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (f := F)
    (univ_mem : Set.univ ∈ 𝓝 x) hc.isCompact (μ := volume)
    hc.isCompact.measure_lt_top.ne (Set.Subset.refl _) hs'.contDiffOn
  have he (y : ℝ) :
      fderiv ℝ (fun z => F z y) x = ρ y • fderiv ℝ f (x - (t*y) • time) :=
    ((f.differentiableAt.hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const ((t*y) • time))).const_smul (ρ y)).fderiv
  have hi : IntegrableOn (fun y => ρ y • fderiv ℝ f (x - (t*y) • time)) (tsupport ρ) :=
    ContinuousOn.integrableOn_compact hc.isCompact
      (hs.continuous.smul (((f.smooth ⊤).continuous_fderiv (by simp)).comp
        (show Continuous (fun y : ℝ => x - (t*y) • time) by fun_prop))).continuousOn
  have h₀ : average ρ f t = fun z => ∫ y in tsupport ρ, F z y := by
    funext z
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hy => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _)).symm
  rw [h₀, hd.fderiv]
  simp_rw [he]
  rw [ContinuousLinearMap.integral_apply hi]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hy => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _)

theorem transfer (hc : HasCompactSupport ρ) (hs : ContDiff ℝ ∞ ρ)
    (f : RealTest) (ht : 0 < t) (x : Point 2) :
    fderiv ℝ (average ρ f t) x time = t⁻¹ * average (deriv ρ) f t x := by
  let u := fun y : ℝ => x - (t*y) • time
  let g := fun y => f (u y)
  let d := fun y => fderiv ℝ f (u y) time
  have hu : Continuous u := by unfold u; fun_prop
  have hg : Continuous g := f.continuous.comp hu
  have hd : Continuous d :=
    ((((f.smooth ⊤).continuous_fderiv (by simp)).comp hu).clm_apply continuous_const)
  have hg' (y) : HasDerivAt g (-t * d y) y := by
    have h : HasDerivAt u ((-t) • time) y := by
      simpa only [mul_one, neg_smul] using
        (((hasDerivAt_id' y).const_mul t).smul_const time).const_sub x
    have h' := (f.hasFDerivAt (u y)).comp_hasDerivAt y h
    rw [map_smul, smul_eq_mul] at h'
    exact h'
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := ρ) (u' := deriv ρ) (v := g) (v' := fun y => -t * d y)
    (fun y _ => (hs.differentiable (by simp) y).hasDerivAt)
    (fun y _ => hg' y)
    ((hs.continuous.mul (continuous_const.mul hd)).integrable_of_hasCompactSupport hc.mul_right)
    (((hs.continuous_deriv (by simp)).mul hg).integrable_of_hasCompactSupport hc.deriv.mul_right)
    ((hs.continuous.mul hg).integrable_of_hasCompactSupport hc.mul_right)
  have he : t * (∫ y, ρ y * d y) = average (deriv ρ) f t x := by
    apply neg_injective
    rw [← neg_mul, ← integral_const_mul, ← show (∫ y, ρ y * (-t * d y)) =
      -average (deriv ρ) f t x from hi]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)
  refine (time_average hc hs f t x).trans ?_
  rw [← he]
  exact (inv_mul_cancel_left₀ ht.ne' _).symm

theorem timeJet_average (hc : HasCompactSupport ρ) (hs : ContDiff ℝ ∞ ρ)
    (f : RealTest) (ht : 0 < t) (n : ℕ) :
    timeJet n (average ρ f t) = fun x => (t⁻¹)^n * average (iteratedDeriv n ρ) f t x := by
  induction n with
  | zero => simp [timeJet]
  | succ n ih =>
    have hk : HasCompactSupport (iteratedDeriv n ρ) :=
      hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (profile_support ρ n)
    have h := profile_smooth hs n
    funext x
    have hd := ((average_smooth hk h f t).differentiable (by simp) x).hasFDerivAt
    have he : fderiv ℝ (fun z => (t⁻¹)^n * average (iteratedDeriv n ρ) f t z) x =
        (t⁻¹)^n • fderiv ℝ (average (iteratedDeriv n ρ) f t) x :=
      (hd.const_smul ((t⁻¹)^n)).fderiv
    change fderiv ℝ (timeJet n (average ρ f t)) x time = _
    rw [ih, he, smul_apply, smul_eq_mul, transfer hk h f ht,
      iteratedDeriv_succ, pow_succ, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey
end

/-!
## Real compact windows with a time derivative bound

The same profile works in every open set. All time derivatives are
controlled in the integral norm, with constants local to each window.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey

open Critical QFTInfra.Foundation Filter MeasureTheory
open Smear (average)
open UniqueCFT.Diamond (time)

/-- Compact windows with Gevrey control in physical time. -/
def windows (s : ℝ) : Set RealTest :=
  {f | HasCompactSupport ⇑f ∧ ∃ C > (0 : ℝ), ∀ n : ℕ,
    (∫ x, ‖timeJet n f x‖) ≤ C^(n+1) * (n.factorial : ℝ)^s}

variable {s : ℝ} {ρ : ℝ → ℝ} {D : Set (Point 2)}

theorem timeJet_support (f : Point 2 → ℝ) (n : ℕ) : tsupport (timeJet n f) ⊆ tsupport f := by
  induction n with
  | zero => exact Set.Subset.refl _
  | succ n ih =>
    exact (tsupport_fderiv_apply_subset ℝ time).trans ih

private theorem estimate_integral (f : Point 2 → ℝ) (hc : HasCompactSupport f)
    (n : ℕ) {A : ℝ} (h : ∀ x, ‖timeJet n f x‖ ≤ A) :
    (∫ x, ‖timeJet n f x‖) ≤ A * volume.real (tsupport f) := by
  refine (Real.le_norm_self _).trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := tsupport f) (fun x hx => ?_)]
  · exact norm_setIntegral_le_of_norm_le_const hc.isCompact.measure_lt_top fun x _ =>
      by simpa only [norm_norm] using h x
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (timeJet_support f n h)), norm_zero]

theorem Profile.subset (h : Profile s ρ) : Smear.family ρ ⊆ windows s := by
  obtain ⟨hs, hc, _, _, C, hC, hb⟩ := h
  rintro g ⟨f,hf,t,ht,he⟩
  rw [windows, Set.mem_ofPred_eq, he]
  have hg := Smear.compact hc hf t
  let L := SchwartzMap.seminorm ℝ 0 0 f
  have hL (z : Point 2) : ‖f z‖ ≤ L := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      SchwartzMap.le_seminorm ℝ 0 0 f z
  let R := volume.real (tsupport ρ)
  let U := volume.real (tsupport (average ρ f t))
  let B := C * L * R * U
  let A := 2 * t⁻¹
  let K := max A B
  have hA : 0 < A := by unfold A; positivity
  have hK : 0 < K := hA.trans_le (le_max_left _ _)
  refine ⟨hg, K, hK, fun n => ?_⟩
  have hz (x : Point 2) : ‖average (iteratedDeriv n ρ) f t x‖ ≤
      C * 2^n * (n.factorial : ℝ)^s * L * R := by
    rw [Smear.average, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := tsupport ρ) (fun y hy => ?_)]
    · refine norm_setIntegral_le_of_norm_le_const hc.isCompact.measure_lt_top fun y _ => ?_
      rw [norm_mul]
      exact mul_le_mul ((Real.norm_eq_abs _).trans_le (hb n y)) (hL _) (norm_nonneg _)
        (by positivity)
    · exact mul_eq_zero_of_left
        (image_eq_zero_of_notMem_tsupport fun h => hy (profile_support ρ n h)) _
  have hv (x : Point 2) : ‖timeJet n (average ρ f t) x‖ ≤
      (t⁻¹)^n * (C * 2^n * (n.factorial : ℝ)^s * L * R) := by
    rw [timeJet_average hc hs f ht, norm_mul, Real.norm_of_nonneg (by positivity :
      0 ≤ (t⁻¹)^n)]
    exact mul_le_mul_of_nonneg_left (hz x) (by positivity)
  refine (estimate_integral _ hg n hv).trans ?_
  have ha : B * A^n ≤ K^(n+1) := by
    rw [pow_succ']
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hA.le (le_max_left _ _) _)
      (by positivity) hK.le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ha
    (show 0 ≤ (n.factorial : ℝ)^s by positivity))
  unfold B A U
  rw [mul_pow]
  ring

theorem tests (hs : 1 < s) (ho : IsOpen D) : Entire.Tests (windows s) D := by
  obtain ⟨ρ,hρ⟩ := exists_profile hs
  intro f hf
  refine closure_mono ?_ (Smear.tests hρ.2.1 hρ.1 hρ.2.2.2.1 ho f hf)
  exact fun _ h => ⟨hρ.subset h.1, h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey
end

/-!
## The scalar criterion on a concrete family of compact windows

Only the time derivatives of an individual test need to obey Gevrey
bounds. The growth estimate concerns a finite table of these windows
at a time, independently of the number and order of the insertions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open MeasureTheory NonGaussian Inversion Orbit
open Rigid (Calibrated line)
open ConformalFieldTheory.Ward (RealTime)
open scoped Topology

variable {μ : FieldLaw 2} {B : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {Δ σ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {D₀ : Set (Point 2)} {a : Point 2}
    (h : Comparison W Δ (line μ 1) region D₀)
    (hm : Reconstructs μ B W) (hu : Calibrated μ Δ) (ha : 0 < line μ 1)
    (hΔ : 0 ≤ Δ) (hd : Δ < 1) (h₀ : D₀ ∈ 𝓝 a) (hsub : D₀ ⊆ region)
    (hs : 1 < σ) (hg : Entire.Growth W (Gevrey.windows σ))

include h hm hu ha hΔ hd h₀ hsub hs hg

theorem Comparison.realTime_of_gevrey (ho : OrthogonalLaw μ) (n : ℕ) (l : Fin n → Fin 2) :
    RealTime Δ (W n l) :=
  h.realTime hm hu ha hΔ hd h₀ hsub (Gevrey.tests hs Shift.region_open)
    (Gevrey.tests hs outside_open) hg ho n l

theorem Comparison.fixed_of_gevrey (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    (∀ n l, RealTime Δ (W n l)) ∧ Scales μ Δ ∧ Law.dimension p μ = Δ ∧
      (∀ t, timeAct p t μ = μ) ∧ Conformal (Magnetic.kernel μ) Δ :=
  h.fixed_of_growth hm hu ha hΔ hd h₀ hsub (Gevrey.tests hs Shift.region_open)
    (Gevrey.tests hs outside_open) hg hν hS hp hμ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
