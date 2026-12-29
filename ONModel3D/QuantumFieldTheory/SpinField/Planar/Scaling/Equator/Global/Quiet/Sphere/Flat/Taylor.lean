module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Mass
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Ring

/-! A common second derivative bound on the compact parameter and
window domain gives a quadratic error for the flat-window expansion
and for its integrated mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Filter MeasureTheory Set Metric Real
open QFTInfra.Foundation (Point radius)
open scoped Topology ContDiff

private def domain : Set (ℝ × Point 2) :=
  {p | 0 < 1+p.1*radius p.2^2/4}

private theorem domain_open : IsOpen domain := by
  have hr : Continuous (fun p : ℝ × Point 2 => radius p.2^2) :=
    smooth_radius.continuous.comp continuous_snd
  exact isOpen_lt continuous_const (continuous_const.add ((continuous_fst.mul hr).div_const 4))

private theorem domain_mem {t : ℝ} (ht : 0 ≤ t) (x : Point 2) : (t,x) ∈ domain := by
  change 0 < 1+t*radius x^2/4
  positivity

private theorem kernel_smooth (Δ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point 2 => flatWeight Δ p.1 p.2) domain :=
  fun _ hp => (flatWeight_smoothAt Δ hp).contDiffWithinAt

private def firstPartial (Δ : ℝ) (p : ℝ × Point 2) : ℝ :=
  fderiv ℝ (fun z : ℝ × Point 2 => flatWeight Δ z.1 z.2) p (1,0)

private def secondPartial (Δ : ℝ) (p : ℝ × Point 2) : ℝ :=
  fderiv ℝ (firstPartial Δ) p (1,0)

private theorem first_smooth (Δ : ℝ) : ContDiffOn ℝ ∞ (firstPartial Δ) domain :=
  ((kernel_smooth Δ).fderiv_of_isOpen domain_open (by simp)).clm_apply contDiffOn_const

private theorem second_smooth (Δ : ℝ) : ContDiffOn ℝ ∞ (secondPartial Δ) domain :=
  ((first_smooth Δ).fderiv_of_isOpen domain_open (by simp)).clm_apply contDiffOn_const

variable {t : ℝ} {x : Point 2}

private theorem along {g : ℝ × Point 2 → ℝ} (h : DifferentiableAt ℝ g (t,x)) :
    HasDerivAt (fun u => g (u,x)) (fderiv ℝ g (t,x) (1,0)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private theorem first_eq (Δ : ℝ) (h : (t,x) ∈ domain) :
    deriv (fun u => flatWeight Δ u x) t = firstPartial Δ (t,x) :=
  (along (((kernel_smooth Δ).contDiffAt (domain_open.mem_nhds h)).differentiableAt (by simp))).deriv

private theorem second_eq (Δ : ℝ) (h : (t,x) ∈ domain) :
    iteratedDeriv 2 (fun u => flatWeight Δ u x) t = secondPartial Δ (t,x) := by
  have hm : ∀ᶠ u in 𝓝 t, (u,x) ∈ domain :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually_mem (domain_open.mem_nhds h)
  have he : deriv (fun u => flatWeight Δ u x) =ᶠ[𝓝 t] fun u => firstPartial Δ (u,x) :=
    hm.mono fun _ hu => first_eq Δ hu
  rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  exact (along (((first_smooth Δ).contDiffAt (domain_open.mem_nhds h)).differentiableAt (by simp))).deriv

private theorem slice_smooth (Δ : ℝ) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (fun u => flatWeight Δ u x) t :=
  (flatWeight_smoothAt Δ (z := (t,x)) (domain_mem ht x)).comp t
    (contDiffAt_id.prodMk contDiffAt_const)

def flatSlope (Δ : ℝ) (x : Point 2) : ℝ := deriv (fun u => flatWeight Δ u x) 0

private theorem slope_continuous (Δ : ℝ) : Continuous (flatSlope Δ) := by
  have h : ContDiffOn ℝ ∞ (fun x : Point 2 => firstPartial Δ (0,x)) univ :=
    (first_smooth Δ).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => domain_mem le_rfl x)
  exact (continuousOn_univ.mp h.continuousOn).congr fun x => (first_eq Δ (domain_mem le_rfl x)).symm

private theorem weight_zero (Δ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∉ closedBall 0 2) :
    flatWeight Δ t x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hy => hx (flatWeight_support Δ ht hy)

private theorem slope_zero (Δ : ℝ) (hx : x ∉ closedBall 0 2) : flatSlope Δ x = 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hd : HasDerivWithinAt (fun u => flatWeight Δ u x) 0 (Icc (0:ℝ) 1) 0 :=
    (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr_of_mem (fun _ ht => weight_zero Δ ht hx) h0
  have hu := uniqueDiffOn_Icc zero_lt_one 0 h0
  exact hu.eq_deriv _ ((slice_smooth Δ le_rfl).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt hd

theorem flatWeight_taylor (Δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ x : Point 2,
      |flatWeight Δ s x - flatWeight Δ 0 x - s*flatSlope Δ x| ≤
        (closedBall (0:Point 2) 2).indicator (fun _ => C*s^2) x := by
  let K := closedBall (0:Point 2) 2
  have hK : Icc (0:ℝ) 1 ×ˢ K ⊆ domain := fun p hp => domain_mem hp.1.1 p.2
  have hcompact : IsCompact (Icc (0:ℝ) 1 ×ˢ K) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := (hcompact.image_of_continuousOn
    ((second_smooth Δ).continuousOn.mono hK).norm).bddAbove
  let C := max 0 B
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  refine ⟨C,le_max_left _ _,fun s hs x => ?_⟩
  by_cases hx : x ∈ K
  · let f (t : ℝ) := flatWeight Δ t x
    have hd : ContDiffOn ℝ (1+1:ℕ) f (Icc 0 1) :=
      fun _ ht => ((slice_smooth Δ ht.1).of_le (by simp)).contDiffWithinAt
    have hbd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖iteratedDerivWithin 2 f (Icc 0 1) t‖ ≤ C := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((slice_smooth Δ ht.1).of_le (by simp)) ht]
      rw [second_eq Δ (domain_mem ht.1 x)]
      exact (hB (mem_image_of_mem _ (show (t,x) ∈ Icc (0:ℝ) 1 ×ˢ K from ⟨ht,hx⟩))).trans
        (le_max_right _ _)
    have hpoly : taylorWithinEval f 1 (Icc 0 1) 0 s = flatWeight Δ 0 x + s*flatSlope Δ x := by
      have he : iteratedDerivWithin 1 f (Icc 0 1) 0 = flatSlope Δ x := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          ((slice_smooth Δ h0.1).of_le (by simp)) h0,iteratedDeriv_one]
        rfl
      rw [show (1:ℕ) = 0+1 from rfl,taylorWithinEval_succ,taylor_within_zero_eval]
      norm_num [he,f,smul_eq_mul]
    have ht := taylor_mean_remainder_bound (n := 1) hd hs hbd
    have he : f s - (flatWeight Δ 0 x + s*flatSlope Δ x) =
        flatWeight Δ s x - flatWeight Δ 0 x - s*flatSlope Δ x := by
      dsimp only [f]
      ring
    rw [hpoly, he] at ht
    rw [indicator_of_mem hx]
    simpa only [f,sub_zero,Real.norm_eq_abs,Nat.factorial_one,Nat.cast_one,div_one] using ht
  · rw [weight_zero Δ hs hx,weight_zero Δ h0 hx,slope_zero Δ hx,indicator_of_notMem hx]
    simp

def flatMassSlope : ℝ := ∫ x, flatSlope 0 x

theorem flatMass_taylor :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1,
      |flatMass s - flatMass 0 - s*flatMassSlope| ≤ C*s^2 := by
  obtain ⟨C,hC,h⟩ := flatWeight_taylor 0
  let K := closedBall (0:Point 2) 2
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK' : MeasurableSet K := hK.isClosed.measurableSet
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hg : Integrable (flatSlope 0) := (slope_continuous 0).integrable_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun _ hx => not_not.mp fun hy => hx (slope_zero 0 hy)) hK.isClosed))
  refine ⟨C*volume.real K,mul_nonneg hC ENNReal.toReal_nonneg,fun s hs => ?_⟩
  let g (x : Point 2) := flatWeight 0 s x - flatWeight 0 0 x - s*flatSlope 0 x
  have hi := ((flatWeight_integrable 0 hs).sub (flatWeight_integrable 0 h0)).sub (hg.const_mul s)
  have hb : Integrable (K.indicator fun _ => C*s^2) :=
    (integrable_indicator_iff hK').mpr (integrableOn_const hK.measure_lt_top.ne)
  have he : (∫ x, g x) = flatMass s - flatMass 0 - s*flatMassSlope := by
    have hh : (∫ x, flatWeight 0 s x - flatWeight 0 0 x) =
        (∫ x, flatWeight 0 s x) - ∫ x, flatWeight 0 0 x :=
      integral_sub (flatWeight_integrable 0 hs) (flatWeight_integrable 0 h0)
    calc
      _ = (∫ x, flatWeight 0 s x - flatWeight 0 0 x) - (∫ x, s*flatSlope 0 x) :=
        integral_sub ((flatWeight_integrable 0 hs).sub (flatWeight_integrable 0 h0))
          (hg.const_mul s)
      _ = _ := by rw [hh, integral_const_mul]; rfl
  calc
    |flatMass s - flatMass 0 - s*flatMassSlope| = ‖∫ x, g x‖ := by
      rw [Real.norm_eq_abs,he]
    _ ≤ ∫ x, ‖g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (K.indicator fun _ => C*s^2) x := integral_mono hi.norm hb fun x => h s hs x
    _ = (C*volume.real K)*s^2 := by rw [integral_indicator_const _ hK',smul_eq_mul]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
