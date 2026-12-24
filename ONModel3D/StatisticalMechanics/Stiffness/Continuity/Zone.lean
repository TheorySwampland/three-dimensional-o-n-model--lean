module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Torus
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Parseval

/-! The real part of a symbol without midpoint displacement is a density on
the period torus. It keeps the continuity of the symbol at every nonzero
momentum of the open cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory Set Amplitude
open scoped ComplexConjugate Topology

/-- The class of a momentum on the torus. -/
def point (k : Momentum) : Torus := fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle)

/-- The lower corner of the cube of half-open unit periods. -/
def corner : Fin 3 → ℝ := fun _ => -(1/2)

/-- The momentum of a class in the half-open period cube. -/
def toZone (t : Torus) : Momentum :=
  (2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc corner t).val

theorem toZone_apply (t : Torus) (i : Fin 3) :
    toZone t i = 2 * Real.pi * (AddCircle.equivIoc 1 (-(1/2)) (t i)).val := rfl

theorem interior_zone : interior zone = {k | ∀ i, -Real.pi < k i ∧ k i < Real.pi} := by
  rw [zone,← pi_univ_Icc,interior_pi_set finite_univ]
  ext k
  simp [interior_Icc]

theorem scaled_mem {k : Momentum} (hk : k ∈ interior zone) (i : Fin 3) :
    k i / (2 * Real.pi) ∈ Ioo (-(1/2)) (-(1/2) + 1) := by
  rw [interior_zone] at hk
  have hp : 0 < 2 * Real.pi := by positivity
  rw [mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith [(hk i).1,(hk i).2]

theorem toZone_point {k : Momentum} (hk : k ∈ interior zone) : toZone (point k) = k := by
  funext i
  rw [toZone_apply,point,AddCircle.equivIoc_coe_of_mem (Ioo_subset_Ioc_self (scaled_mem hk i))]
  field_simp

theorem continuousAt_toZone {k : Momentum} (hk : k ∈ interior zone) :
    ContinuousAt toZone (point k) := by
  refine continuousAt_pi.mpr fun i => ?_
  have hn : point k i ≠ ((-(1/2) : ℝ) : UnitAddCircle) := by
    intro h
    have hm := scaled_mem hk i
    have h1 := AddCircle.equivIoc_coe_of_mem (Ioo_subset_Ioc_self hm)
    have h2 : ((-(1/2) : ℝ) : UnitAddCircle) = ((1/2 : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_add_period 1 (-(1/2))]
      norm_num
    have h3 := AddCircle.equivIoc_coe_of_mem
      (show (1/2 : ℝ) ∈ Ioc (-(1/2)) (-(1/2) + 1) by constructor <;> norm_num)
    have he : ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle) = ((1/2 : ℝ) : UnitAddCircle) :=
      h.trans h2
    rw [he,h3] at h1
    linarith [hm.2]
  have hc : ContinuousAt (fun t : Torus => t i) (point k) := (continuous_apply i).continuousAt
  exact continuousAt_const.mul (continuousAt_subtypeVal.comp
    (ContinuousAt.comp (f := fun t : Torus => t i)
      (AddCircle.continuousAt_equivIoc 1 (-(1/2)) hn) hc))

theorem wave_point (x : Site) (k : Momentum) :
    wave x (point k) = Complex.exp (Complex.I * (∑ i, k i * (x i : ℝ) : ℝ)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [wave_eq,point,fourier_coe_apply]
  rw [Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
  push_cast
  field_simp

private theorem box_ae : ({x : Momentum | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} : Set Momentum)
    =ᵐ[volume] cell := by
  have h := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    (f := corner) (g := fun i => corner i + 1)
  have h1 : ({x : Momentum | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} : Set Momentum) =
      univ.pi fun i => Ioc (corner i) (corner i + 1) := by
    ext x
    simp
  have h2 : Icc corner (fun i => corner i + 1) = cell := by
    unfold cell corner
    norm_num
  rw [h1,← h2]
  exact h

private theorem preserving : MeasurePreserving (UnitAddTorus.measurableEquivPiIoc corner) haar
    (Measure.comap Subtype.val volume) := UnitAddTorus.measurePreserving_equivPiIoc corner

theorem integral_toZone (f : Momentum → ℂ) (hf : IntegrableOn f cell) :
    Integrable (fun t => f (UnitAddTorus.measurableEquivPiIoc corner t).val) haar ∧
      ∫ t, f (UnitAddTorus.measurableEquivPiIoc corner t).val ∂haar = ∫ t in cell, f t := by
  have hm : MeasurableSet {x : Momentum | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioc
  constructor
  · refine (preserving.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (g := fun y => f y.val)).mpr ?_
    exact (integrableOn_iff_comap_subtypeVal hm).mp (hf.congr_set_ae box_ae)
  · refine (preserving.integral_comp (MeasurableEquiv.measurableEmbedding _)
      (fun y => f y.val)).trans ?_
    rw [← setIntegral_congr_set box_ae]
    exact integral_subtype_comap hm f

variable {K : Site → ℝ} {F : Momentum → ℂ}

theorem toZone_eq (t : Torus) :
    toZone t = (2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc corner t).val := rfl

theorem toTorus_box (t : Torus) :
    toTorus (UnitAddTorus.measurableEquivPiIoc corner t).val = t :=
  (UnitAddTorus.measurableEquivPiIoc corner).symm_apply_apply t

theorem density_of_symbol (h : HasSymbol K 0 F) (hK : ∀ x, K (-x) = K x) :
    Density K (fun t => (F (toZone t)).re) := by
  have hs := integrableOn_scaled h.1
  have hi : Integrable (fun t => F (toZone t)) haar := (integral_toZone _ hs).1
  have hv (x : Site) : (∫ t, wave x t * F (toZone t) ∂haar) = K x := by
    rw [kernel_eq h x]
    have hw : IntegrableOn (fun t => turn x t * F ((2 * Real.pi) • t)) cell :=
      Integrable.bdd_mul hs (continuous_turn x).aestronglyMeasurable
        (.of_forall fun t => (norm_turn x t).le)
    rw [← (integral_toZone _ hw).2]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [← mFourier_toTorus,toTorus_box,toZone_eq]
    rfl
  refine ⟨hi.re,fun x => ?_⟩
  have hc : (∫ t, wave x t * conj (F (toZone t)) ∂haar) = K x := by
    have he (t : Torus) : wave x t * conj (F (toZone t)) = conj (wave (-x) t * F (toZone t)) := by
      rw [wave_neg,map_mul,Complex.conj_conj]
    simp only [he]
    rw [integral_conj,hv,hK,Complex.conj_ofReal]
  have he (t : Torus) : wave x t * (((F (toZone t)).re : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (wave x t * F (toZone t) + wave x t * conj (F (toZone t))) := by
    rw [Complex.re_eq_add_conj]
    ring
  have h1 := integrable_wave_mul hi x
  have h2 := integrable_wave_mul ((LipschitzWith.integrable_comp_iff_of_antilipschitz
    Complex.isometry_conj.lipschitzWith Complex.isometry_conj.antilipschitzWith
    (map_zero _)).mpr hi) x
  simp only [he]
  rw [integral_const_mul]
  refine (congrArg _ (integral_add h1 h2)).trans ?_
  refine (congrArg _ (congrArg₂ (· + ·) (hv x) hc)).trans ?_
  ring

theorem density_continuousAt (h : HasSymbol K 0 F) {k : Momentum} (hk : k ∈ interior zone)
    (h0 : k ≠ 0) : ContinuousAt (fun t => (F (toZone t)).re) (point k) := by
  have hF : ContinuousAt F k :=
    h.2.1.continuousAt ((isOpen_interior.sdiff isClosed_singleton).mem_nhds ⟨hk,h0⟩)
  rw [← toZone_point hk] at hF
  exact Complex.continuous_re.continuousAt.comp (hF.comp (continuousAt_toZone hk))

theorem density_point {k : Momentum} (hk : k ∈ interior zone) :
    (F (toZone (point k))).re = (F k).re := by rw [toZone_point hk]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
