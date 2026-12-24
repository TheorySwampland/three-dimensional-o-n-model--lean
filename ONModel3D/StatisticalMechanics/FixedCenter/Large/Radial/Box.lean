module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Definition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.OneMarginal

/-! Integration over lengths in a finite box with the Gaussian weight,
uniform-phase-diagram/arm/radial.md, lines 18–45. A reading whose restriction to
one length is a derivative with vanishing boundary values has integral zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory LeeYang PhaseDiagram
open scoped unitInterval

variable {P : Type} [Fintype P]

/-- The law `r ^ n dr` on the lengths up to `R`. -/
def lengthLaw (n : ℕ) (R : ℝ) : Measure (Set.Icc (0 : ℝ) R) :=
  ((volume : Measure ℝ).comap Subtype.val).withDensity fun r => ENNReal.ofReal (r.val ^ n)

variable {n : ℕ} {R : ℝ}

instance : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) R → ℝ)) := by
  refine ⟨?_⟩
  rw [comap_subtypeVal_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

instance : IsFiniteMeasure (lengthLaw n R) := by
  unfold lengthLaw
  refine isFiniteMeasure_withDensity_ofReal (Integrable.hasFiniteIntegral ?_)
  exact (continuous_subtypeVal.pow n).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_lengthLaw (hR : 0 ≤ R) (f : ℝ → ℝ) :
    ∫ r, f r.val ∂lengthLaw n R = ∫ r in (0 : ℝ)..R, r ^ n * f r := by
  have hm : Measurable fun r : Set.Icc (0 : ℝ) R => ENNReal.ofReal (r.val ^ n) :=
    (measurable_subtypeVal.pow_const n).ennreal_ofReal
  rw [lengthLaw, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le hR,
    ← integral_Icc_eq_integral_Ioc, ← integral_subtype_comap measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (pow_nonneg r.property.1 n), smul_eq_mul]

theorem lengthLaw_pos (hR : 0 < R) : 0 < (lengthLaw n R).real Set.univ := by
  have h := integral_lengthLaw (n := n) hR.le fun _ => 1
  simp only [integral_const, smul_eq_mul, mul_one, integral_pow] at h
  rw [h, zero_pow n.succ_ne_zero, sub_zero]
  positivity

/-- The real lengths. -/
def len (t : P → Set.Icc (0 : ℝ) R) : P → ℝ := fun p => t p

omit [Fintype P] in
theorem continuous_len : Continuous (len (P := P) (R := R)) :=
  continuous_pi fun p => continuous_subtypeVal.comp (continuous_apply p)

omit [Fintype P] in
theorem len_update [DecidableEq P] (t : P → Set.Icc (0 : ℝ) R) (p : P) (r : Set.Icc (0 : ℝ) R) :
    len (Function.update t p r) = Function.update (len t) p r.val := by
  funext q
  by_cases h : q = p
  · subst h
    simp [len]
  · simp [len, h]

/-- The product law on the box of lengths. -/
def boxLaw (P : Type) [Fintype P] (n : ℕ) (R : ℝ) : Measure (P → Set.Icc (0 : ℝ) R) :=
  Measure.pi fun _ => lengthLaw n R

instance : IsFiniteMeasure (boxLaw P n R) := inferInstanceAs (IsFiniteMeasure (Measure.pi _))

theorem integrable_box {F : (P → Set.Icc (0 : ℝ) R) → ℝ} (hF : Continuous F) :
    Integrable F (boxLaw P n R) := hF.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- One length is integrated twice at the price of its total mass. -/
theorem integral_slice [DecidableEq P] {F : (P → Set.Icc (0 : ℝ) R) → ℝ} (hF : Continuous F)
    (p : P) : ∫ t, ∫ r, F (Function.update t p r) ∂lengthLaw n R ∂boxLaw P n R =
      (lengthLaw n R).real Set.univ * ∫ t, F t ∂boxLaw P n R := by
  let ρ := lengthLaw n R
  let e := (Homeomorph.piSplitAt p fun _ => Set.Icc (0 : ℝ) R).symm
  have hu : Continuous fun x : (P → Set.Icc (0 : ℝ) R) × Set.Icc (0 : ℝ) R =>
      F (Function.update x.1 p x.2) := hF.comp (continuous_fst.update p continuous_snd)
  have hG : Continuous fun t => ∫ r, F (Function.update t p r) ∂ρ := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ρ) hu isCompact_univ
  have he (u r : Set.Icc (0 : ℝ) R) (y : {q : P // q ≠ p} → Set.Icc (0 : ℝ) R) :
      Function.update (e (u, y)) p r = e (r, y) := by
    funext q
    by_cases h : q = p
    · subst h
      simp [e]
    · simp [e, h]
  let ν := Measure.pi fun _ : {q : P // q ≠ p} => ρ
  have h1 := QuantumFieldTheory.SpinField.Critical.Charge.Needle.integral_marginal
    (fun _ : P => ρ) p hG
  have h2 := QuantumFieldTheory.SpinField.Critical.Charge.Needle.integral_marginal
    (fun _ : P => ρ) p hF
  have h3 (u : Set.Icc (0 : ℝ) R) :
      QuantumFieldTheory.SpinField.Critical.Charge.Needle.marginal (fun _ : P => ρ) p
        (fun t => ∫ r, F (Function.update t p r) ∂ρ) u = ∫ t, F t ∂boxLaw P n R := by
    change ∫ y, ∫ r, F (Function.update (e (u, y)) p r) ∂ρ ∂ν = _
    simp only [he]
    refine Eq.trans ?_ h2.symm
    have hc : Continuous fun x : ({q : P // q ≠ p} → Set.Icc (0 : ℝ) R) × Set.Icc (0 : ℝ) R =>
        F (e (x.2, x.1)) := hF.comp (e.continuous.comp (continuous_snd.prodMk continuous_fst))
    exact integral_integral_swap (f := fun y r => F (e (r, y)))
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  refine h1.trans ?_
  simp only [h3, integral_const, smul_eq_mul]
  rfl

/-- The Gaussian weight of the lengths. -/
def density (t : P → ℝ) : ℝ := Real.exp (-∑ p, t p ^ 2 / 2)

theorem density_pos (t : P → ℝ) : 0 < density t := Real.exp_pos _

theorem continuous_density : Continuous (density (P := P)) :=
  (continuous_finsetSum _ fun p _ => ((continuous_apply p).pow 2).div_const 2).neg.rexp

/-- The weighted integral of a reading of the lengths. -/
def gauss (n : ℕ) (R : ℝ) : C(P → ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∫ t, F (len t) * density (len t) ∂boxLaw P n R
  map_add' F G := by
    simp only [ContinuousMap.add_apply, add_mul]
    exact integral_add
      (integrable_box ((F.continuous.comp continuous_len).mul (continuous_density.comp continuous_len)))
      (integrable_box ((G.continuous.comp continuous_len).mul (continuous_density.comp continuous_len)))
  map_smul' c F := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
      RingHom.id_apply]

theorem gauss_apply (F : C(P → ℝ, ℝ)) :
    gauss n R F = ∫ t, F (len t) * density (len t) ∂boxLaw P n R := rfl

theorem integrable_gauss (F : C(P → ℝ, ℝ)) :
    Integrable (fun t => F (len t) * density (len t)) (boxLaw P n R) :=
  integrable_box ((F.continuous.comp continuous_len).mul (continuous_density.comp continuous_len))

theorem gauss_mono {F G : C(P → ℝ, ℝ)}
    (h : ∀ t : P → ℝ, (∀ p, 0 ≤ t p) → (∀ p, t p ≤ R) → F t ≤ G t) :
    gauss n R F ≤ gauss n R G :=
  integral_mono (integrable_gauss F) (integrable_gauss G) fun t =>
    mul_le_mul_of_nonneg_right (h _ (fun p => (t p).property.1) fun p => (t p).property.2)
      (density_pos _).le

variable [DecidableEq P]

theorem gauss_slice (hR : 0 ≤ R) (F : C(P → ℝ, ℝ)) (p : P) :
    ∫ t, (∫ r in (0 : ℝ)..R, r ^ n * (F (Function.update (len t) p r) *
        density (Function.update (len t) p r))) ∂boxLaw P n R =
      (lengthLaw n R).real Set.univ * gauss n R F := by
  refine Eq.trans ?_ (integral_slice ((F.continuous.comp continuous_len).mul
    (continuous_density.comp continuous_len)) p)
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [Pi.mul_apply, Function.comp_apply]
  simp only [len_update]
  exact (integral_lengthLaw hR fun r => F (Function.update (len t) p r) *
    density (Function.update (len t) p r)).symm

/-- An inequality between the integrals over one length for all other lengths. -/
theorem gauss_le_of_slice (hR : 0 < R) {F G : C(P → ℝ, ℝ)} (p : P)
    (h : ∀ t : P → ℝ, (∀ p, 0 ≤ t p) → (∀ p, t p ≤ R) →
      ∫ r in (0 : ℝ)..R, r ^ n * (F (Function.update t p r) * density (Function.update t p r)) ≤
        ∫ r in (0 : ℝ)..R, r ^ n * (G (Function.update t p r) * density (Function.update t p r))) :
    gauss n R F ≤ gauss n R G := by
  refine le_of_mul_le_mul_left ?_ (lengthLaw_pos (n := n) hR)
  rw [← gauss_slice hR.le F p, ← gauss_slice hR.le G p]
  have hi (F : C(P → ℝ, ℝ)) : Integrable (fun t => ∫ r in (0 : ℝ)..R, r ^ n *
      (F (Function.update (len t) p r) * density (Function.update (len t) p r))) (boxLaw P n R) := by
    refine integrable_box ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 R
    have hu : Continuous fun x : (P → Set.Icc (0 : ℝ) R) × ℝ => Function.update (len x.1) p x.2 :=
      (continuous_len.comp continuous_fst).update p continuous_snd
    exact (continuous_snd.pow n).mul ((F.continuous.comp hu).mul (continuous_density.comp hu))
  exact integral_mono (hi F) (hi G) fun t =>
    h _ (fun p => (t p).property.1) fun p => (t p).property.2

/-- A derivative in one length with vanishing boundary values integrates to zero. -/
theorem gauss_eq_zero (hR : 0 < R) (F : C(P → ℝ, ℝ)) (p : P) (Φ : (P → ℝ) → ℝ → ℝ)
    (hd : ∀ t r, HasDerivAt (Φ t)
      (r ^ n * (F (Function.update t p r) * density (Function.update t p r))) r)
    (h0 : ∀ t, Φ t 0 = 0) (h1 : ∀ t, Φ t R = 0) : gauss n R F = 0 := by
  have h := gauss_slice (n := n) hR.le F p
  have hz (t : P → ℝ) : ∫ r in (0 : ℝ)..R, r ^ n * (F (Function.update t p r) *
      density (Function.update t p r)) = 0 := by
    have hu : Continuous fun r : ℝ => Function.update t p r := continuous_const.update p continuous_id
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd t r)
      (((continuous_id.pow n).mul ((F.continuous.comp hu).mul
        (continuous_density.comp hu))).intervalIntegrable _ _), h0, h1, sub_zero]
  simp only [hz, integral_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (lengthLaw_pos hR).ne'

theorem hasDerivAt_density (t : P → ℝ) (p : P) (r : ℝ) :
    HasDerivAt (fun r => density (Function.update t p r))
      (-(r * density (Function.update t p r))) r := by
  have hs (r : ℝ) : ∑ q, Function.update t p r q ^ 2 / 2 =
      r ^ 2 / 2 + ∑ q ∈ Finset.univ.erase p, t q ^ 2 / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun q hq => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)])
  simp only [density, hs]
  have h := (((hasDerivAt_pow 2 r).div_const 2).add_const
    (∑ q ∈ Finset.univ.erase p, t q ^ 2 / 2)).neg.exp
  refine h.congr_deriv ?_
  norm_num
  ring


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
