module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cubic
public import NonzeroQFT.AngularGeneration
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry

/-! Translations and signed permutations of a field limit. Reindexing
the full summable fluctuation works for arbitrary vector Schwartz tests,
including both slots of the inverted two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState signedPermutation)
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (CubicLabel shiftProbe shiftProbe_apply planeRotation coordinatePlaneRotation_mulVec_left
    coordinatePlaneRotation_mulVec_right coordinatePlaneRotation_mulVec_other)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N} {R : ℕ → Scale} {μ : FieldLaw N}

theorem stationary_of_limit (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (b : SpinSpace N) : Stationary (fieldPair μ b) := by
  intro z f g
  have hs (u : RealTest) :
      spatialShift (-z) (directionTest b u) = directionTest b (shiftProbe z u) := by
    ext x : 1
    rw [spatialShift_apply, directionTest_apply, directionTest_apply, shiftProbe_apply,
      sub_eq_add_neg]
  have h := mixedMoment_spatialShift he hβ rfl hR hl (-z)
    ![directionTest b f, directionTest b g]
  simpa only [mixedMoment, fieldPair, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hs] using h

theorem fluctuation_reindex (v : SpinSpace N) (r : Scale) (e : Site ≃ Site)
    (f g : SpinTest N) (hfg : ∀ x, g (samplePoint r x) = f (samplePoint r (e x)))
    (σ : SpinConfiguration N) :
    fluctuation v r (σ ∘ e) g = fluctuation v r σ f := by
  have h := e.hasSum_iff.mpr ((isFluctuation v r).2 σ f)
  refine ((isFluctuation v r).2 (σ ∘ e) g).unique (h.congr_fun ?_)
  intro x
  change r.val ^ (-(5 : ℝ) / 2) * ⟪g (samplePoint r x), (σ (e x)).val - v⟫_ℝ =
    r.val ^ (-(5 : ℝ) / 2) * ⟪f (samplePoint r (e x)), (σ (e x)).val - v⟫_ℝ
  rw [hfg]

theorem mixedMoment_cubic_of_limit (hc : Critical.HasCubicSymmetry ν)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation v (R n))) μ)
    (a : CubicLabel) {k : ℕ} (f g : Fin k → SpinTest N)
    (hfg : ∀ i x, g i x = f i (a.pointEquiv x)) :
    mixedMoment μ g = mixedMoment μ f := by
  let ε (i : Fin 3) : ℤ := if a.2 i then -1 else 1
  have hε (i) : ε i = 1 ∨ ε i = -1 := by unfold ε; split <;> simp
  let e := Equiv.ofBijective (signedPermutation a.1 ε)
    (Wall.signedPermutation_bijective a.1 ε hε)
  have hs (r : Scale) (x : Site) : samplePoint r (e x) = a.pointEquiv (samplePoint r x) := by
    funext i
    change samplePoint r (signedPermutation a.1 ε x) i = _
    by_cases h : a.2 i = true <;>
      simp [samplePoint, signedPermutation, ε, h, CubicLabel.pointEquiv_apply, neg_div]
  have hm : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ e) ν.toMeasure ν.toMeasure :=
    hc a.1 ε hε
  refine tendsto_nhds_unique_of_eventuallyEq (hl.2 k g).2.2 (hl.2 k f).2.2 ?_
  filter_upwards with n
  rw [mixedMoment_fluctuation, mixedMoment_fluctuation]
  have hi := integral_map hm.aemeasurable
    ((continuous_product g).comp (continuous_fluctuation v (R n))).aestronglyMeasurable
  rw [hm.map_eq] at hi
  refine hi.trans (integral_congr_ae ?_)
  filter_upwards with σ
  exact Finset.prod_congr rfl fun i _ => fluctuation_reindex v (R n) e (f i) (g i)
    (fun x => by rw [hs, hfg]) σ

theorem integral_cubic_of_limit (hr : IsReflectionPositiveState ν.toMeasure)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation v (R n))) μ)
    (a : CubicLabel) (f g F G : SpinTest N)
    (hf : ∀ x, F x = f (a.pointEquiv x)) (hg : ∀ x, G x = g (a.pointEquiv x)) :
    (∫ ω, ω F * ω G ∂μ.toMeasure) = ∫ ω, ω f * ω g ∂μ.toMeasure := by
  have h := mixedMoment_cubic_of_limit hr.cubic hl a ![f,g] ![F,G]
    (fun i => by fin_cases i; exact hf; exact hg)
  simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

theorem cubic_of_limit (hr : IsReflectionPositiveState ν.toMeasure)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation v (R n))) μ)
    (b : SpinSpace N) : Cubic (fieldPair μ b) := by
  intro a f g
  exact integral_cubic_of_limit hr hl a (directionTest b f) (directionTest b g)
    (directionTest b (a.orbitProbe f)) (directionTest b (a.orbitProbe g))
    (fun _ => rfl) (fun _ => rfl)

def vectorInversion : SpinTest N →L[ℝ] SpinTest N :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ)

def scalarInversion : RealTest →L[ℝ] RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ)

theorem vectorInversion_apply (f : SpinTest N) (x : Point 2) :
    vectorInversion f x = f (-x) := rfl

theorem scalarInversion_apply (f : RealTest) (x : Point 2) :
    scalarInversion f x = f (-x) := rfl

theorem vectorInversion_directionTest (b : SpinSpace N) (f : RealTest) :
    vectorInversion (directionTest b f) = directionTest b (scalarInversion f) := by
  ext x : 1
  rfl

theorem hasCompactSupport_scalarInversion {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(scalarInversion f)) :=
  hf.comp_homeomorph (ContinuousLinearEquiv.neg ℝ).toHomeomorph

private def inversionLabel : CubicLabel := (Equiv.refl _, fun _ => true)

private theorem pointEquiv_inversionLabel (x : Point 2) :
    inversionLabel.pointEquiv x = -x := by
  funext i
  simp [inversionLabel]

theorem integral_vectorInversion (hr : IsReflectionPositiveState ν.toMeasure)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation v (R n))) μ) (f g : SpinTest N) :
    (∫ ω, ω (vectorInversion f) * ω (vectorInversion g) ∂μ.toMeasure) =
      ∫ ω, ω f * ω g ∂μ.toMeasure := by
  refine integral_cubic_of_limit hr hl inversionLabel f g _ _ ?_ ?_ <;>
    intro x <;> rw [pointEquiv_inversionLabel, vectorInversion_apply]

variable {P : Pair}

theorem smoothed_neg (h : Cubic P) (r : ℝ) (hr : 0 < r) (x : Point 2) :
    smoothed P r hr (-x) = smoothed P r hr x := by
  rw [← pointEquiv_inversionLabel, h.smoothed]

theorem smoothed_quarter (h : Cubic P) (r : ℝ) (hr : 0 < r) (i j : Fin 3)
    (hij : i ≠ j) (x : Point 2) :
    smoothed P r hr ((planeRotation i j (Real.pi / 2)).mulVec x) = smoothed P r hr x := by
  let a : CubicLabel := (Equiv.swap i j, fun k => decide (k = i))
  refine Eq.trans ?_ (h.smoothed r hr a x)
  apply congrArg (smoothed P r hr)
  funext k
  rcases eq_or_ne k i with rfl | hki
  · simp [a, planeRotation, coordinatePlaneRotation_mulVec_left hij]
  rcases eq_or_ne k j with rfl | hkj
  · simp [a, planeRotation, coordinatePlaneRotation_mulVec_right hij, hij.symm]
  · simp [a, planeRotation, coordinatePlaneRotation_mulVec_other hki hkj,
      Equiv.swap_apply_of_ne_of_ne hki hkj, hki]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
