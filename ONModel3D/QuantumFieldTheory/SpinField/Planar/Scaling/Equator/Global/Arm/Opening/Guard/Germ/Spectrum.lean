module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Packet
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Consequences of the exact cone

The energy bounds each transverse momentum with constant one. A matrix element
at the center of a square is then at most the mean over the four corners, and
every matrix element at positive time is analytic in transverse translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical Critical.Rotation MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation NonzeroQFT
open Rigid.Packet (exists_measure Represents)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror packetEnergyFourier
  packetEnergyFourierKernel)
open NonGaussian.Harmonic.Spectrum (kernel_norm)
open scoped Topology InnerProductSpace

variable {M : MomentFamily 2} {i : Fin 3} {h : Reflected M (coordinateFieldMirror i)}
    {σ : FiniteMeasure EnergyPoint} {x z : h.gram.Space} {t d : ℝ}

private theorem kernel_integrable (hs : Represents h x σ) (ht : 0 ≤ t) (y : Plane) :
    Integrable (packetEnergyFourierKernel t y) σ.toMeasure := by
  refine (integrable_const (1 : ℝ)).mono' (by unfold packetEnergyFourierKernel; fun_prop) ?_
  filter_upwards [hs.positive] with q hq
  rw [kernel_norm]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hq))

private theorem kernel_re (t : ℝ) (y : Plane) (q : EnergyPoint) :
    (packetEnergyFourierKernel t y q).re = Real.exp (-(t * q.1)) * Real.cos (⟪q.2, y⟫_ℝ) := by
  simp [packetEnergyFourierKernel, Complex.exp_re]

private theorem coefficient_re (hs : Represents h x σ) (ht : 0 ≤ t) (y : Plane) :
    (coefficient h x t y).re =
      ∫ q, Real.exp (-(t * q.1)) * Real.cos (⟪q.2, y⟫_ℝ) ∂σ.toMeasure := by
  rw [← hs.coeff t ht y, packetEnergyFourier]
  refine (integral_re (kernel_integrable hs ht y)).symm.trans (integral_congr_ae ?_)
  exact .of_forall fun q => kernel_re t y q

private theorem cosh_lower (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h₁ : |x / 2| ≤ |Real.sinh (x / 2)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have h₂ := sq_le_sq.mpr h₁
  have h₃ := Real.cosh_two_mul (x / 2)
  rw [Real.cosh_sq, mul_div_cancel₀ x (two_ne_zero' ℝ)] at h₃
  linarith only [h₂, h₃]

private theorem corners {E p : ℝ} (hp : |p| ≤ E) (d : ℝ) :
    4 ≤ Real.exp (-(d * E)) + Real.exp (d * E) + 2 * Real.cos (p * d) := by
  have hc : Real.cosh (p * d) ≤ Real.cosh (d * E) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hp.trans (le_abs_self E)) (abs_nonneg d)
  have h₁ := cosh_lower (p * d)
  have h₂ := Real.one_sub_sq_div_two_le_cos (x := p * d)
  rw [Real.cosh_eq (d * E)] at hc
  linarith only [hc, h₁, h₂]

/-- The value at the center is at most the mean over the four corners. -/
theorem four_corners (hr : JointMirrors M) (x : h.gram.Space) (hd : 0 ≤ d) (hdt : d ≤ t)
    (j : Fin 2) : 4 * (coefficient h x t 0).re ≤ (coefficient h x (t + d) 0).re +
      (coefficient h x (t - d) 0).re + (coefficient h x t (EuclideanSpace.single j d)).re +
      (coefficient h x t (EuclideanSpace.single j (-d))).re := by
  obtain ⟨σ, hs⟩ := exists_measure h x
  have ht : 0 ≤ t := hd.trans hdt
  have hp : 0 ≤ t + d := add_nonneg ht hd
  have hm : 0 ≤ t - d := sub_nonneg.mpr hdt
  have hi {s : ℝ} (hs' : 0 ≤ s) (y : Plane) :
      Integrable (fun q : EnergyPoint => Real.exp (-(s * q.1)) * Real.cos (⟪q.2, y⟫_ℝ))
        σ.toMeasure :=
    (kernel_integrable hs hs' y).re.congr (.of_forall fun q => kernel_re s y q)
  rw [coefficient_re hs ht, coefficient_re hs hp, coefficient_re hs hm, coefficient_re hs ht,
    coefficient_re hs ht, ← integral_const_mul, ← integral_add (hi hp 0) (hi hm 0),
    ← integral_add ((hi hp 0).fun_add (hi hm 0)) (hi ht _),
    ← integral_add (((hi hp 0).fun_add (hi hm 0)).fun_add (hi ht _)) (hi ht _)]
  refine integral_mono_ae ((hi ht 0).const_mul 4)
    ((((hi hp 0).fun_add (hi hm 0)).fun_add (hi ht _)).fun_add (hi ht _)) ?_
  filter_upwards [hs.in_cone hr] with q hq
  have hc := mul_le_mul_of_nonneg_left (corners (hq j) d) (Real.exp_pos (-(t * q.1))).le
  have h₁ : Real.exp (-((t + d) * q.1)) = Real.exp (-(t * q.1)) * Real.exp (-(d * q.1)) := by
    rw [← Real.exp_add]
    ring_nf
  have h₂ : Real.exp (-((t - d) * q.1)) = Real.exp (-(t * q.1)) * Real.exp (d * q.1) := by
    rw [← Real.exp_add]
    ring_nf
  have h₃ (u : ℝ) : ⟪q.2, EuclideanSpace.single j u⟫_ℝ = q.2 j * u := by
    simp [EuclideanSpace.inner_single_right, mul_comm]
  rw [inner_zero_right, Real.cos_zero, h₁, h₂, h₃, h₃, mul_neg, Real.cos_neg]
  linarith only [hc]

private theorem coefficient_analytic (hr : JointMirrors M) (x : h.gram.Space) (ht : 0 < t)
    (j : Fin 2) (u : ℝ) :
    AnalyticAt ℝ (fun u : ℝ => coefficient h x t (EuclideanSpace.single j u)) u := by
  obtain ⟨σ, hs⟩ := exists_measure h x
  let X (q : EnergyPoint) : ℝ := q.2 j
  let w (q : EnergyPoint) : ℝ := Real.exp (-(t * q.1))
  have hw : Measurable w := by unfold w; fun_prop
  let ρ := σ.toMeasure.withDensity fun q => ENNReal.ofReal (w q)
  have hsub : Set.Ioo (-t) t ⊆ integrableExpSet X ρ := by
    intro r hr'
    change Integrable (fun q => Real.exp (r * X q)) ρ
    rw [integrable_withDensity_iff hw.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (integrable_const (1 : ℝ)).mono' (by unfold X; fun_prop) ?_
    filter_upwards [hs.in_cone hr] with q hq
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_one_iff.mpr ?_
    have h₁ : r * X q ≤ |r| * |X q| := (le_abs_self _).trans_eq (abs_mul _ _)
    have h₂ := mul_le_mul (abs_le.mpr ⟨hr'.1.le, hr'.2.le⟩) (hq j) (abs_nonneg _) ht.le
    linarith only [h₁, h₂]
  have hz : (Complex.I * (u : ℂ)).re ∈ interior (integrableExpSet X ρ) := by
    refine interior_mono hsub ?_
    rw [isOpen_Ioo.interior_eq]
    simpa using ht
  have ha : AnalyticAt ℝ (complexMGF X ρ) ((fun u : ℝ => Complex.I * (u : ℂ)) u) :=
    (analyticAt_complexMGF hz).restrictScalars (𝕜 := ℝ)
  have hl : AnalyticAt ℝ (fun u : ℝ => Complex.I * (u : ℂ)) u :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt u)
  refine (AnalyticAt.comp (g := complexMGF X ρ) (f := fun u : ℝ => Complex.I * (u : ℂ))
    ha hl).congr (.of_forall fun s => ?_)
  refine Eq.trans ?_ (hs.coeff t ht.le _)
  rw [packetEnergyFourier]
  change (∫ q, Complex.exp (Complex.I * (s : ℂ) * (X q : ℂ)) ∂ρ) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, packetEnergyFourierKernel, Complex.exp_add,
    Complex.real_smul, Complex.ofReal_exp]
  refine congrArg (_ * ·) (congrArg Complex.exp ?_)
  rw [mul_assoc, show ⟪q.2, EuclideanSpace.single j s⟫_ℝ = s * X q by
    simp [EuclideanSpace.inner_single_right, X], Complex.ofReal_mul]

/-- Matrix elements at positive time are analytic in one transverse translation. -/
theorem orbit_analytic (hr : JointMirrors M) (x z : h.gram.Space) (ht : 0 < t) (j : Fin 2) :
    AnalyticOnNhd ℝ (fun u : ℝ => ⟪x, orbit h t (EuclideanSpace.single j u) z⟫_ℂ) Set.univ := by
  intro u _
  have ha (y : h.gram.Space) := coefficient_analytic hr y ht j u
  have hc := ((((ha (x + z)).sub (ha (x - z))).sub
    (analyticAt_const (v := Complex.I) |>.mul (ha (x + Complex.I • z)))).add
      (analyticAt_const (v := Complex.I) |>.mul (ha (x - Complex.I • z)))).mul
        (analyticAt_const (v := (4 : ℂ)⁻¹))
  refine hc.congr (.of_forall fun s => ?_)
  simp only [coefficient, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, map_add, map_sub, map_smul,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, Complex.conj_I]
  linear_combination (-(⟪x, orbit h t (EuclideanSpace.single j s) z⟫_ℂ) / 2 +
    ⟪z, orbit h t (EuclideanSpace.single j s) x⟫_ℂ / 2) * Complex.I_mul_I

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
