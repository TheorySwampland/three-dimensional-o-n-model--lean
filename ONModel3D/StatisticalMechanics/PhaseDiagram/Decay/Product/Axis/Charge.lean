module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeAxis

/-! The first two charges as covariances of one real reading,
large-charge/tensorhardy.md, section on axis sums. A rotation by an eighth of a
turn identifies the real and the imaginary part of the square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis

open MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric HasPositiveSpinMoments rotate
  planeRotation)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The reading whose covariance is the first charge. -/
def single (i : Fin N) (s : Spin N) : ℝ := Real.sqrt 2 * s.val i

/-- The reading whose covariance is the second charge. -/
def product (i j : Fin N) (s : Spin N) : ℝ := Real.sqrt 8 * (s.val i * s.val j)

theorem continuous_component (k : Fin N) : Continuous fun s : Spin N => s.val k :=
  (EuclideanSpace.proj k).continuous.comp continuous_subtypeVal

theorem continuous_single (i : Fin N) : Continuous (single i) :=
  (continuous_component i).const_mul _

theorem continuous_product (i j : Fin N) : Continuous (product i j) :=
  ((continuous_component i).mul (continuous_component j)).const_mul _

private theorem integrable {f : SpinConfiguration N → ℝ} (hf : Continuous f) :
    Integrable f ν.toMeasure :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem charge_one (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν) (i j : Fin N)
    (x : Site) : charge i j 1 ν x = 2 / N * spinTwoPoint ν x := by
  have hc (k : Fin N) (y : Site) : Continuous fun σ : SpinConfiguration N => (σ y).val k :=
    (continuous_component k).comp (continuous_apply y)
  have hz : Continuous fun σ : SpinConfiguration N =>
      coord i j (σ 0) ^ 1 * (starRingEnd ℂ) (coord i j (σ x)) ^ 1 := by
    have := continuous_coord i j
    fun_prop
  have he (σ : SpinConfiguration N) :
      (coord i j (σ 0) ^ 1 * (starRingEnd ℂ) (coord i j (σ x)) ^ 1).re =
        (σ 0).val i * (σ x).val i + (σ 0).val j * (σ x).val j := by
    simp [coord]
  have hr := integral_re (𝕜 := ℂ) (hz.integrable_of_hasCompactSupport (μ := ν.toMeasure)
    (.of_compactSpace _))
  simp only [RCLike.re_eq_complex_re,he] at hr
  have hi (k : Fin N) : Integrable (fun σ : SpinConfiguration N => (σ 0).val k * (σ x).val k)
      ν.toMeasure := integrable ((hc k 0).mul (hc k x))
  rw [charge,← hr,integral_add (hi i) (hi j),hs.coordinate_pair ht,hs.coordinate_pair ht,sub_zero]
  ring

/-- The rotated product is half the difference of the squares. -/
private theorem rotate_product (h : i ≠ j) (σ : SpinConfiguration N) (y : Site) :
    (rotate (planeRotation h (Real.pi / 4)) σ y).val i *
      (rotate (planeRotation h (Real.pi / 4)) σ y).val j =
        ((σ y).val j ^ 2 - (σ y).val i ^ 2) / 2 := by
  change planeRotation h (Real.pi / 4) (σ y).val i * planeRotation h (Real.pi / 4) (σ y).val j = _
  rw [Critical.planeRotation_first,Critical.planeRotation_second,Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination ((σ y).val j ^ 2 - (σ y).val i ^ 2) / 4 * h2

private theorem mean_product (hs : IsSpinSymmetric ν) (h : i ≠ j) (x : Site) :
    (∫ σ, (σ x).val i * (σ x).val j ∂ν.toMeasure) = 0 := by
  have hc (k : Fin N) (y : Site) : Continuous fun σ : SpinConfiguration N => (σ y).val k :=
    (continuous_component k).comp (continuous_apply y)
  have hr := hs.integral_rotate (planeRotation h (Real.pi / 2))
    (g := fun σ : SpinConfiguration N => (σ x).val i * (σ x).val j) ((hc i x).mul (hc j x))
  have he (σ : SpinConfiguration N) :
      (rotate (planeRotation h (Real.pi / 2)) σ x).val i *
        (rotate (planeRotation h (Real.pi / 2)) σ x).val j = -((σ x).val i * (σ x).val j) := by
    change planeRotation h (Real.pi / 2) (σ x).val i *
      planeRotation h (Real.pi / 2) (σ x).val j = _
    rw [Critical.planeRotation_first,Critical.planeRotation_second,Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    ring
  simp only [he,integral_neg] at hr
  linarith

theorem charge_two (hs : IsSpinSymmetric ν) (h : i ≠ j) (x : Site) :
    charge i j 2 ν x =
      8 * ∫ σ, (σ 0).val i * (σ 0).val j * ((σ x).val i * (σ x).val j) ∂ν.toMeasure := by
  have hc (k : Fin N) (y : Site) : Continuous fun σ : SpinConfiguration N => (σ y).val k :=
    (continuous_component k).comp (continuous_apply y)
  have hp : Continuous fun σ : SpinConfiguration N =>
      (σ 0).val i * (σ 0).val j * ((σ x).val i * (σ x).val j) :=
    ((hc i 0).mul (hc j 0)).mul ((hc i x).mul (hc j x))
  have hd : Continuous fun σ : SpinConfiguration N =>
      ((σ 0).val j ^ 2 - (σ 0).val i ^ 2) * ((σ x).val j ^ 2 - (σ x).val i ^ 2) :=
    (((hc j 0).pow 2).sub ((hc i 0).pow 2)).mul (((hc j x).pow 2).sub ((hc i x).pow 2))
  have hz : Continuous fun σ : SpinConfiguration N =>
      coord i j (σ 0) ^ 2 * (starRingEnd ℂ) (coord i j (σ x)) ^ 2 := by
    have := continuous_coord i j
    fun_prop
  have he (σ : SpinConfiguration N) :
      (coord i j (σ 0) ^ 2 * (starRingEnd ℂ) (coord i j (σ x)) ^ 2).re =
        ((σ 0).val j ^ 2 - (σ 0).val i ^ 2) * ((σ x).val j ^ 2 - (σ x).val i ^ 2) +
          4 * ((σ 0).val i * (σ 0).val j * ((σ x).val i * (σ x).val j)) := by
    simp [coord,sq]
    ring
  have hr := integral_re (𝕜 := ℂ) (hz.integrable_of_hasCompactSupport (μ := ν.toMeasure)
    (.of_compactSpace _))
  simp only [RCLike.re_eq_complex_re,he] at hr
  have hq := hs.integral_rotate (planeRotation h (Real.pi / 4)) hp
  simp only [rotate_product] at hq
  have hq' : (∫ σ : SpinConfiguration N, ((σ 0).val j ^ 2 - (σ 0).val i ^ 2) *
      ((σ x).val j ^ 2 - (σ x).val i ^ 2) ∂ν.toMeasure) =
      4 * ∫ σ, (σ 0).val i * (σ 0).val j * ((σ x).val i * (σ x).val j) ∂ν.toMeasure := by
    rw [← hq,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with σ
    ring
  rw [charge,← hr,integral_add (integrable hd) ((integrable hp).const_mul 4),integral_const_mul,hq']
  ring

theorem reading_one (h : Threshold.BoundaryState β ν) (i j : Fin N) :
    IsReading ν (single i) (charge i j 1 ν) := by
  obtain ⟨hr,hs,hp⟩ := Threshold.signed_input h.pos h.zero h.stationary h.gibbs
  refine ⟨hr,continuous_single i,fun x y => ?_,fun x => ?_⟩
  · have hm (y : Site) : (∫ σ : SpinConfiguration N, single i (σ y) ∂ν.toMeasure) = 0 := by
      have hn := hs.integral_rotate (LinearIsometryEquiv.neg ℝ)
        ((continuous_single i).comp (continuous_apply y))
      have he (σ : SpinConfiguration N) :
          (single i ∘ fun σ : SpinConfiguration N => σ y) (rotate (LinearIsometryEquiv.neg ℝ) σ) =
            -single i (σ y) := mul_neg _ _
      simp only [he,integral_neg] at hn
      simp only [Function.comp_apply] at hn
      linarith
    have hL (y : Site) : MemLp (fun σ : SpinConfiguration N => single i (σ y)) 2 ν.toMeasure :=
      ((continuous_single i).comp (continuous_apply y)).memLp_of_hasCompactSupport
        (.of_compactSpace _)
    rw [covariance_comm,covariance_eq_sub (hL y) (hL x),hm,zero_mul,sub_zero,
      charge_one hs h.stationary]
    have he (σ : SpinConfiguration N) : ((fun σ : SpinConfiguration N => single i (σ y)) *
        fun σ : SpinConfiguration N => single i (σ x)) σ = 2 * ((σ y).val i * (σ x).val i) := by
      rw [Pi.mul_apply,single,single,mul_mul_mul_comm,← sq,Real.sq_sqrt (by norm_num)]
    simp only [he,integral_const_mul,hs.coordinate_pair h.stationary]
    ring
  · rw [charge_one hs h.stationary]
    exact mul_nonneg (by positivity) (hp.twoPoint_nonneg x)

theorem reading_two (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    IsReading ν (product i j) (charge i j 2 ν) := by
  obtain ⟨hr,hs,hp⟩ := Threshold.signed_input h.pos h.zero h.stationary h.gibbs
  have hc (k : Fin N) (y : Site) : Continuous fun σ : SpinConfiguration N => (σ y).val k :=
    (continuous_component k).comp (continuous_apply y)
  refine ⟨hr,continuous_product i j,fun x y => ?_,fun x => ?_⟩
  · have hL (y : Site) : MemLp (fun σ : SpinConfiguration N => product i j (σ y)) 2 ν.toMeasure :=
      ((continuous_product i j).comp (continuous_apply y)).memLp_of_hasCompactSupport
        (.of_compactSpace _)
    have hm (y : Site) : (∫ σ : SpinConfiguration N, product i j (σ y) ∂ν.toMeasure) = 0 := by
      simp only [product,integral_const_mul,mean_product hs hij,mul_zero]
    rw [covariance_comm,covariance_eq_sub (hL y) (hL x),hm,zero_mul,sub_zero,charge_two hs hij]
    have he (σ : SpinConfiguration N) : ((fun σ : SpinConfiguration N => product i j (σ y)) *
        fun σ : SpinConfiguration N => product i j (σ x)) σ =
          8 * ((σ y).val i * (σ y).val j * ((σ x).val i * (σ x).val j)) := by
      rw [Pi.mul_apply,product,product,mul_mul_mul_comm,← sq,Real.sq_sqrt (by norm_num)]
    simp only [he,integral_const_mul]
    have hcont : Continuous fun σ : SpinConfiguration N =>
        (σ 0).val i * (σ 0).val j * ((σ (x-y)).val i * (σ (x-y)).val j) :=
      ((hc i 0).mul (hc j 0)).mul ((hc i _).mul (hc j _))
    have hm' := integral_map (μ := ν.toMeasure) (h.stationary y).aemeasurable
      hcont.aestronglyMeasurable
    rw [(h.stationary y).map_eq] at hm'
    simp only [add_zero,add_sub_cancel] at hm'
    rw [hm']
  · rw [charge_two hs hij]
    refine mul_nonneg (by norm_num) ?_
    have hm := hp 4 ![i,j,i,j] ![0,0,x,x]
    simp only [Critical.spinMoment,Fin.prod_univ_four] at hm
    convert hm using 3
    simp [mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis
end
