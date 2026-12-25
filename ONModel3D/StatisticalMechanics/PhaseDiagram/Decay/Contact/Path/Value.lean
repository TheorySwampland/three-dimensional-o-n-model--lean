module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Cut
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Radial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Unnormalized means at a table of squared radii. The vector at `x` has the
length `sqrt (q x)`, and the Jacobian `∏ x, q x ^ (N / 2 - 1)` is included,
traceaxis/active.md. The flux identity of one sphere is written in the squared
radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open FixedCenter.Large (Response.scale Response.continuous_scale Response.flux Response.slope
  Response.continuous_slope)
open Length (pole)
open LeeYang (prior)
open scoped InnerProductSpace
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+}

/-- The table of vectors. -/
abbrev Field (I : Type) (N : ℕ+) := I → SpinSpace N

/-- The action of a graph on a table of vectors. -/
def action (g : Bridge.Graph I E) (ξ : Field I N) : ℝ :=
  ∑ e, g.coupling e * ⟪ξ (g.left e), ξ (g.right e)⟫_ℝ

theorem contDiff_action (g : Bridge.Graph I E) : ContDiff ℝ 1 (action (N := N) g) :=
  ContDiff.sum fun e _ => contDiff_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => SpinSpace N) (g.left e)).contDiff.inner ℝ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => SpinSpace N) (g.right e)).contDiff)

/-- The table of vectors of squared lengths `q`. -/
def spread' (q : I → ℝ) (σ : I → Spin N) : Field I N := Response.scale (fun x => √(q x)) σ

/-- The unnormalized mean of `G` at the table `q`. -/
def value (g : Bridge.Graph I E) (G : Field I N → ℂ) (q : I → ℝ) : ℂ :=
  (jacobian N q : ℂ) * ∫ σ, G (spread' q σ) * Complex.exp (action g (spread' q σ)) ∂prior I N

theorem half_pos' (hN : 2 ≤ N.val) : 0 ≤ half N - 1 := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [half]
  linarith

omit [Fintype I] in
theorem continuous_spread : Continuous fun p : (I → ℝ) × (I → Spin N) => spread' p.1 p.2 :=
  Response.continuous_scale.comp ((continuous_pi fun x =>
    Real.continuous_sqrt.comp ((continuous_apply x).comp continuous_fst)).prodMk continuous_snd)

theorem continuous_value (hN : 2 ≤ N.val) (g : Bridge.Graph I E) {G : Field I N → ℂ}
    (hG : Continuous G) : Continuous (value g G) := by
  have h1 : Continuous fun q : I → ℝ => (jacobian N q : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_finsetProd _ fun x _ =>
      (Real.continuous_rpow_const (half_pos' hN)).comp (continuous_apply x))
  have h2 := continuous_parametric_integral_of_continuous (μ := prior I N)
    (f := fun (q : I → ℝ) σ => G (spread' q σ) * Complex.exp (action g (spread' q σ)))
    ((hG.comp continuous_spread).mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      ((contDiff_action g).continuous.comp continuous_spread)))) isCompact_univ
  simp only [Measure.restrict_univ] at h2
  exact h1.mul h2

theorem good_of_continuous {f : (I → ℝ) → ℂ} (hf : Continuous f) : Good f := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨hf.measurable, M, fun q hq => hM q hq⟩

theorem good_value (hN : 2 ≤ N.val) (g : Bridge.Graph I E) {G : Field I N → ℂ}
    (hG : Continuous G) : Good (value g G) := good_of_continuous (continuous_value hN g hG)

/-- Substitution of the squared radius. -/
theorem integral_root (hN : 2 ≤ N.val) {P : ℝ → ℂ} (hP : Continuous P) {q : ℝ} (hq : 0 ≤ q) :
    ∫ s in (0 : ℝ)..√q, ((s ^ (N.val - 1) : ℝ) : ℂ) * P s =
      1 / 2 * ∫ t in (0 : ℝ)..q, ((t ^ (half N - 1) : ℝ) : ℂ) * P √t := by
  have hc : Continuous fun s : ℝ => ((s ^ (N.val - 1) : ℝ) : ℂ) * P s :=
    (Complex.continuous_ofReal.comp (continuous_pow _)).mul hP
  let L (ρ : ℝ) : ℂ := ∫ s in (0 : ℝ)..ρ, ((s ^ (N.val - 1) : ℝ) : ℂ) * P s
  have hL (ρ : ℝ) : HasDerivAt L (((ρ ^ (N.val - 1) : ℝ) : ℂ) * P ρ) ρ :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hr : Continuous fun t : ℝ => t ^ (half N - 1) := Real.continuous_rpow_const (half_pos' hN)
  have hpow {t : ℝ} (ht : 0 < t) : t ^ (half N - 1) * √t = √t ^ (N.val - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
      Nat.cast_sub (by omega), half]
    congr 1
    push_cast
    ring
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => L √t)
      (1 / 2 * (((t ^ (half N - 1) : ℝ) : ℂ) * P √t)) t := by
    have h := (hL √t).scomp t (Real.hasDerivAt_sqrt ht.ne')
    refine h.congr_deriv ?_
    have hst : (√t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    rw [Complex.real_smul, ← hpow ht]
    push_cast
    field_simp
  have hLc : Continuous fun t : ℝ => L √t :=
    (continuous_iff_continuousAt.mpr fun ρ => (hL ρ).continuousAt).comp Real.continuous_sqrt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq hLc.continuousOn
    (fun t ht => hd t ht.1) ((continuous_const.mul ((Complex.continuous_ofReal.comp hr).mul
      (hP.comp Real.continuous_sqrt))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hF
  rw [hF]
  simp [L]

variable [DecidableEq I]

/-- The flux identity for a complex function. -/
theorem flux_complex (hN : 2 ≤ N.val) {H : Field I N → ℂ} (hH : ContDiff ℝ 1 H) (r : I → ℝ) (a : I)
    (c : Fin N) (ρ : ℝ) :
    ((ρ ^ (N.val - 1) : ℝ) : ℂ) * ∫ σ, ((σ a).val c : ℂ) *
        H (Response.scale (Function.update r a ρ) σ) ∂prior I N =
      ∫ s in (0 : ℝ)..ρ, ((s ^ (N.val - 1) : ℝ) : ℂ) *
        ∫ σ, fderiv ℝ H (Response.scale (Function.update r a s) σ) (Pi.single a (pole c))
          ∂prior I N := by
  have hcoord : Continuous fun σ : I → Spin N => (((σ a).val c : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply a)))
  have hu : Continuous fun p : ℝ × (I → Spin N) => Response.scale (Function.update r a p.1) p.2 :=
    Response.continuous_scale.comp ((continuous_const.update a continuous_fst).prodMk continuous_snd)
  have hi {F : (I → Spin N) → ℂ} (hF : Continuous F) : Integrable F (prior I N) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD : Continuous fun p : ℝ × (I → Spin N) =>
      fderiv ℝ H (Response.scale (Function.update r a p.1) p.2) (Pi.single a (pole c)) :=
    ((hH.continuous_fderiv one_ne_zero).comp hu).clm_apply continuous_const
  have hDs (s : ℝ) : Integrable (fun σ : I → Spin N => fderiv ℝ H
      (Response.scale (Function.update r a s) σ) (Pi.single a (pole c))) (prior I N) :=
    hi (hD.comp (continuous_const (y := s) |>.prodMk continuous_id))
  have hEs : Integrable (fun σ : I → Spin N => ((σ a).val c : ℂ) *
      H (Response.scale (Function.update r a ρ) σ)) (prior I N) :=
    hi (hcoord.mul (hH.continuous.comp (hu.comp (continuous_const.prodMk continuous_id))))
  have hP : Continuous fun s : ℝ => ((s ^ (N.val - 1) : ℝ) : ℂ) *
      ∫ σ, fderiv ℝ H (Response.scale (Function.update r a s) σ) (Pi.single a (pole c))
        ∂prior I N := by
    refine (Complex.continuous_ofReal.comp (continuous_pow _)).mul ?_
    have h := continuous_parametric_integral_of_continuous (μ := prior I N)
      (f := fun s σ => fderiv ℝ H (Response.scale (Function.update r a s) σ) (Pi.single a (pole c)))
      hD isCompact_univ
    simpa only [Measure.restrict_univ] using h
  have key (ℓ : ℂ →L[ℝ] ℝ) : ℓ (((ρ ^ (N.val - 1) : ℝ) : ℂ) * ∫ σ, ((σ a).val c : ℂ) *
        H (Response.scale (Function.update r a ρ) σ) ∂prior I N) =
      ℓ (∫ s in (0 : ℝ)..ρ, ((s ^ (N.val - 1) : ℝ) : ℂ) *
        ∫ σ, fderiv ℝ H (Response.scale (Function.update r a s) σ) (Pi.single a (pole c))
          ∂prior I N) := by
    have hm (x : ℝ) (z : ℂ) : ℓ ((x : ℂ) * z) = x * ℓ z := by
      rw [← Complex.real_smul, map_smul, smul_eq_mul]
    have h := Response.flux hN (ℓ.contDiff.comp hH) r a c ρ
    rw [hm, ← ℓ.integral_comp_comm hEs,
      ← ℓ.intervalIntegral_comp_comm (hP.intervalIntegrable _ _)]
    simp only [hm]
    refine h.trans (intervalIntegral.integral_congr fun s _ => ?_)
    beta_reduce
    rw [← ℓ.integral_comp_comm (hDs s)]
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun σ => ?_))
    beta_reduce
    rw [Response.slope, (ℓ.hasFDerivAt.comp _
      ((hH.differentiable one_ne_zero) _).hasFDerivAt).fderiv]
    rfl
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
