module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointInput
public import NonzeroQFT.RegularityNativeMirror
public import NonzeroQFT.RegularityMoment
public import NonzeroQFT.RegularityBump
public import NonzeroQFT.OSTensorPower

/-! A common radius controls the support of a product of labelled
unit tests. On the ordered chart their joint evaluation converges to the
continuous representative, independently of the shapes of the tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Metric Set
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (exists_realTensor IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest unitBumpTest_add
    shiftProbe shiftProbe_apply coordinateFieldMirror coordinateFieldMirror_reflect_isometry)

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {μ : FieldLaw N}
  {i : Fin 3} {k : ℕ} {x : Config 2 k} {f : Fin k → RealTest} {r : ℝ}

def productTest (f : Fin k → RealTest) : Test 2 k := (exists_realTensor k f).choose

@[simp] theorem productTest_apply (f : Fin k → RealTest) (x : Config 2 k) :
    productTest f x = (∏ j, f j (x j) : ℝ) :=
  (exists_realTensor k f).choose_spec x

theorem moment_product (h : RepresentsMoments μ M) (a : Fin k → Fin N)
    (f : Fin k → RealTest) :
    M k a (productTest f) = (mixedMoment μ (fun j => componentTest (a j) (f j)) : ℂ) :=
  h.tensor a f _ (productTest_apply _)

theorem productTest_support (hr : 0 ≤ r)
    (hf : ∀ j, IsUnitBumpAt (f j) (x j) r) :
    tsupport ⇑(productTest f) ⊆ closedBall x r := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall,dist_pi_le_iff hr]
  intro j
  apply mem_closedBall.mp
  apply (hf j).support
  intro hz
  apply hy
  rw [productTest_apply,Finset.prod_eq_zero (Finset.mem_univ j) hz,Complex.ofReal_zero]

theorem productTest_mass (hf : ∀ j, IsUnitBumpAt (f j) (x j) r) :
    (∫ y, productTest f y) = 1 := by
  simp only [productTest_apply,integral_complex_ofReal]
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [fun j => (hf j).mass,Finset.prod_const_one,Complex.ofReal_one]

theorem productTest_norm (hf : ∀ j, IsUnitBumpAt (f j) (x j) r) (y : Config 2 k) :
    ‖productTest f y‖ = ∏ j, f j (y j) := by
  rw [productTest_apply,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (Finset.prod_nonneg fun j _ => (hf j).nonneg _)

theorem ChartDensity.product_limit (hd : ChartDensity M K) (a : Fin k → Fin N)
    (hx : x ∈ chart k) {ι : Type*} {l : Filter ι}
    (F : ι → Fin k → RealTest) (R : ι → ℝ) (hr : Tendsto R l (𝓝 0))
    (hb : ∀ᶠ t in l, ∀ j, IsUnitBumpAt (F t j) (x j) (R t)) :
    Tendsto (fun t => M k a (productTest (F t))) l (𝓝 (K k a x : ℂ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : ContinuousAt (fun y => (K k a y : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp
      ((hd.continuous k a).continuousAt ((chart_open k).mem_nhds hx))
  have hnear := Metric.tendsto_nhds.mp hc (ε/2) (half_pos hε)
  obtain ⟨δ,hδ,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((chart_open k).mem_nhds hx) hnear)
  filter_upwards [hb,hr.eventually_le_const hδ] with t ht hle
  have hf (j) : IsUnitBumpAt (F t j) (x j) δ := (ht j).mono hle
  let T := productTest (F t)
  have hs : tsupport ⇑T ⊆ closedBall x δ := productTest_support hδ.le hf
  have hcompact : HasCompactSupport ⇑T :=
    (isCompact_closedBall x δ).of_isClosed_subset (isClosed_tsupport _) hs
  have hsep : Disjoint (tsupport ⇑T) (QFTInfra.OsterwalderSchraderAxiom.coincidenceLocus 2 k) := by
    apply disjoint_left.mpr
    rintro y hy ⟨u,v,huv,he⟩
    exact huv (chart_injective (hball (hs hy)).1 he)
  have hrepr := (hd.represents (throughWord a) k).2.2.2 T hcompact hsep
  simp only [throughWord_self] at hrepr
  have hI := T.continuous.integrable_of_hasCompactSupport (μ := volume) hcompact
  have hmass : (∫ y, T y) = 1 := productTest_mass hf
  have hmass' : (∫ y, ‖T y‖) = 1 := by
    simp only [T,productTest_norm hf]
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [fun j => (hf j).mass,Finset.prod_const_one]
  change dist (M k a T) _ < ε
  rw [dist_eq_norm,hrepr.2,← mul_one (K k a x : ℂ),← hmass,← integral_const_mul,
    ← integral_sub hrepr.1 (hI.const_mul _)]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (hI.norm.const_mul (ε/2)) ?_) ?_
  · filter_upwards with y
    rw [← sub_mul,norm_mul]
    by_cases hy : T y = 0
    · simp [hy]
    have hdist : dist (K k a y : ℂ) (K k a x : ℂ) < ε/2 :=
      (hball (hs (subset_tsupport _ hy))).2
    rw [dist_eq_norm] at hdist
    exact mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _)
  · rw [integral_const_mul,hmass',mul_one]
    exact half_lt_self hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
