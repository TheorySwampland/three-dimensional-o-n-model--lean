module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPole
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Riemann sums of a Laplacian against the Newton kernel vanish away from
the support of the test function, uniformly over compact sets of poles. The
sum is the integral of a function constant on the cells of side `1 / R`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space kernel laplacian divField integral_kernel_laplacian compact_laplacian
  continuous_laplacian)
open scoped Topology

/-- The site whose cell of side `1 / R` contains `x`. -/
def corner (R : ℕ) (x : Space) : Site := fun k => ⌊(R:ℝ) * x k⌋

theorem measurable_corner (R : ℕ) : Measurable (corner R) := by
  unfold corner
  fun_prop

theorem norm_corner_le {R : ℕ} (hR : 0 < R) (x : Space) :
    ‖point R (corner R x) - x‖ ≤ 2 / R := by
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have h (k : Fin 3) : ((point R (corner R x) - x) k)^2 ≤ (1/(R:ℝ))^2 := by
    have h1 := Int.floor_le ((R:ℝ) * x k)
    have h2 := Int.lt_floor_add_one ((R:ℝ) * x k)
    have he : (point R (corner R x) - x) k = ((⌊(R:ℝ) * x k⌋ : ℤ) - (R:ℝ) * x k) / R := by
      change ((⌊(R:ℝ) * x k⌋ : ℤ) : ℝ) / R - x k = _
      field_simp
    rw [he]
    apply sq_le_sq'
    · rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hr.le
    · exact div_le_div_of_nonneg_right (by linarith) hr.le
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  have he : (2/(R:ℝ))^2 = 4 * (1/(R:ℝ))^2 := by ring
  nlinarith [h 0,h 1,h 2,sq_nonneg (1/(R:ℝ))]

theorem volume_corner {R : ℕ} (hR : 0 < R) (z : Site) :
    volume.real (corner R ⁻¹' {z}) = ((R:ℝ)^3)⁻¹ := by
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have he : corner R ⁻¹' {z} = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      univ.pi (fun k => Ico ((z k : ℝ) / R) (((z k : ℝ) + 1) / R)) := by
    ext x
    simp only [corner,mem_preimage,mem_singleton_iff,mem_univ_pi,mem_Ico,funext_iff,
      Int.floor_eq_iff,div_le_iff₀ hr,lt_div_iff₀ hr,mul_comm (R:ℝ)]
  rw [he,Measure.real,(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico_toReal fun k => div_le_div_of_nonneg_right (by linarith) hr.le]
  simp only [← sub_div,add_sub_cancel_left,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    one_div,inv_pow]

/-- A finite sum over sites as an integral over cells. -/
theorem sum_eq_integral {R : ℕ} (hR : 0 < R) {f : Site → ℝ} {B : Finset Site}
    (h : ∀ z ∉ B, f z = 0) : ∑ z ∈ B, f z = (R:ℝ)^3 * ∫ x, f (corner R x) := by
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hm (z : Site) : MeasurableSet (corner R ⁻¹' {z}) :=
    measurable_corner R (measurableSet_singleton z)
  have hv (z : Site) : volume (corner R ⁻¹' {z}) ≠ ⊤ := by
    intro ht
    have h := volume_corner hR z
    rw [Measure.real,ht,ENNReal.toReal_top] at h
    exact (inv_pos.mpr (pow_pos hr 3)).ne h
  have he (x : Space) : f (corner R x) =
      ∑ z ∈ B, (corner R ⁻¹' {z}).indicator (fun _ => f z) x := by
    classical
    have hi (z : Site) : (corner R ⁻¹' {z}).indicator (fun _ => f z) x =
        if corner R x = z then f z else 0 := by
      by_cases hx : corner R x = z
      · rw [ite_eq_left hx,indicator_of_mem (show x ∈ corner R ⁻¹' {z} from hx)]
      · rw [ite_eq_right hx,indicator_of_notMem (show x ∉ corner R ⁻¹' {z} from hx)]
    rw [Finset.sum_congr rfl fun z _ => hi z,Finset.sum_ite_eq]
    split_ifs with hx
    · rfl
    · exact h _ hx
  simp only [he]
  rw [integral_finsetSum _ fun z _ => (integrable_indicator_iff (hm z)).mpr
    (integrableOn_const (hv z)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_indicator_const _ (hm z),volume_corner hR,smul_eq_mul,
    mul_inv_cancel_left₀ (pow_pos hr 3).ne']

variable {F : Space → Space → ℝ}

theorem tendsto_corner (hF : Continuous fun p : Space × Space => F p.1 p.2) {M L : ℝ}
    (hM : ∀ y x, |F y x| ≤ M) (hL : ∀ y x, L ≤ ‖x‖ → F y x = 0) (y : Space) :
    Tendsto (fun p : ℕ × Space => ∫ x, F p.2 (point p.1 (corner p.1 x)))
      (atTop ×ˢ 𝓝 y) (𝓝 (∫ x, F y x)) := by
  have hp : ∀ᶠ p : ℕ × Space in atTop ×ˢ 𝓝 y, 0 < p.1 := tendsto_fst.eventually_gt_atTop 0
  refine tendsto_integral_filter_of_dominated_convergence
    ((Metric.closedBall (0:Space) (L+2)).indicator fun _ => M) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun p => Measurable.aestronglyMeasurable ?_
    exact (hF.comp (continuous_const.prodMk continuous_id)).measurable.comp
      ((measurable_of_countable (point p.1)).comp (measurable_corner p.1))
  · filter_upwards [hp] with p hp
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0:Space) (L+2)
    · rw [indicator_of_mem hx]
      exact hM _ _
    · rw [indicator_of_notMem hx,hL,norm_zero]
      rw [mem_closedBall_zero_iff,not_le] at hx
      have h1 : (1:ℝ) ≤ p.1 := by exact_mod_cast hp
      have h2 : 2 / (p.1:ℝ) ≤ 2 := div_le_self zero_le_two h1
      have h3 := norm_corner_le hp x
      have h4 := norm_sub_norm_le x (point p.1 (corner p.1 x))
      rw [norm_sub_rev] at h4
      linarith
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (measure_closedBall_lt_top).ne)
  · refine Eventually.of_forall fun x => ?_
    have hc : Tendsto (fun p : ℕ × Space => point p.1 (corner p.1 x)) (atTop ×ˢ 𝓝 y) (𝓝 x) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (hp.mono fun p hp => norm_corner_le hp x)
        ((tendsto_const_div_atTop_nhds_zero_nat 2).comp tendsto_fst)
    exact (hF.tendsto (y,x)).comp (tendsto_snd.prodMk_nhds hc)

/-- Riemann sums of a family converge, uniformly on compact sets of parameters. -/
theorem family_sum (hF : Continuous fun p : Space × Space => F p.1 p.2) {M : ℝ} {L : ℕ}
    (hM : ∀ y x, |F y x| ≤ M) (hL : ∀ y x, (L:ℝ) ≤ ‖x‖ → F y x = 0) {Y : Set Space}
    (hY : IsCompact Y) {I : Space → ℝ} (hI : Continuous I) (h0 : ∀ y ∈ Y, ∫ x, F y x = I y)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop, ∀ y ∈ Y,
      |∑ x ∈ box (L * R), F y (point R x) - (R:ℝ)^3 * I y| ≤ ε * (R:ℝ)^3 := by
  have h : {p : ℕ × Space | |(∫ x, F p.2 (point p.1 (corner p.1 x))) - I p.2| < ε} ∈
      atTop ×ˢ 𝓝ˢ Y := by
    refine hY.mem_prod_nhdsSet_of_forall fun y hy => ?_
    have ht := ((tendsto_corner hF hM hL y).sub ((hI.tendsto y).comp tendsto_snd)).abs
    rw [h0 y hy,sub_self,abs_zero] at ht
    exact ht.eventually_lt_const hε
  filter_upwards [Eventually.curry h,eventually_gt_atTop 0] with R hR hp y hy
  have hr : (0:ℝ) < R := by exact_mod_cast hp
  have hz (z : Site) (hz : z ∉ box (L * R)) : F y (point R z) = 0 := by
    apply hL
    by_contra! hn
    apply hz
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (abs_le.mp ?_)
    have hk : |(z k : ℝ) / R| < L := (PiLp.norm_apply_le (point R z) k).trans_lt hn
    rw [abs_div,abs_of_pos hr,div_lt_iff₀ hr] at hk
    exact_mod_cast hk.le
  rw [sum_eq_integral hp hz,← mul_sub,abs_mul,abs_of_pos (pow_pos hr 3),mul_comm]
  exact mul_le_mul_of_nonneg_right (hR.self_of_nhdsSet y hy).le (pow_pos hr 3).le

/-- Riemann sums of a family with vanishing integrals are small, uniformly on
compact sets of parameters. -/
theorem family_sum_small (hF : Continuous fun p : Space × Space => F p.1 p.2) {M : ℝ} {L : ℕ}
    (hM : ∀ y x, |F y x| ≤ M) (hL : ∀ y x, (L:ℝ) ≤ ‖x‖ → F y x = 0) {Y : Set Space}
    (hY : IsCompact Y) (h0 : ∀ y ∈ Y, ∫ x, F y x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ y ∈ Y, |∑ x ∈ box (L * R), F y (point R x)| ≤ ε * (R:ℝ)^3 := by
  simpa only [mul_zero,sub_zero] using
    family_sum hF hM hL hY (I := fun _ => 0) continuous_const h0 hε

variable {φ : Space → ℝ}

theorem laplacian_eq_zero {x : Space} (hx : x ∉ tsupport φ) : laplacian φ x = 0 := by
  rw [laplacian,divField]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact image_eq_zero_of_notMem_tsupport (f := Newton.slope (Newton.slope φ i) i) fun h => hx
    (tsupport_fderiv_apply_subset ℝ (Newton.axis i)
      (tsupport_fderiv_apply_subset ℝ (Newton.axis i) h))

/-- The Newton potential of a Laplacian. -/
theorem integral_laplacian_inv (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (y : Space) :
    ∫ x, laplacian φ x * ‖x - y‖⁻¹ = -(4 * Real.pi) * φ y := by
  have hs (u : Space → ℝ) (i : Fin 3) :
      Newton.slope (fun x => u (x + y)) i = fun x => Newton.slope u i (x + y) := by
    funext x
    exact congrArg (fun T : Space →L[ℝ] ℝ => T (Newton.axis i)) (fderiv_comp_add_right y)
  have h := integral_kernel_laplacian (fun x => φ (x + y))
    (hφ.comp (contDiff_id.add contDiff_const)) (hc.comp_homeomorph (Homeomorph.addRight y))
  rw [zero_add] at h
  rw [neg_mul,← mul_neg,← h,← integral_const_mul,
    ← integral_add_right_eq_self (fun x => laplacian φ x * ‖x - y‖⁻¹) y]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have := Real.pi_pos
  simp only [laplacian,divField,hs,kernel,add_sub_cancel_right,mul_inv]
  field_simp

/-- Riemann sums of a Laplacian against the Newton kernel with a pole off the support. -/
theorem laplacian_sum_small (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) {Y : Set Space}
    (hY : IsCompact Y) (hd : Disjoint Y (tsupport φ)) {L : ℕ}
    (hL : tsupport φ ⊆ Metric.ball 0 L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ y ∈ Y,
      |∑ x ∈ box (L * R), laplacian φ (point R x) * ‖point R x - y‖⁻¹| ≤ ε * (R:ℝ)^3 := by
  obtain ⟨δ,hδ,hs⟩ := Metric.exists_pos_forall_lt_edist hY (isClosed_tsupport φ) hd
  have hp : (0:ℝ) < δ := hδ
  obtain ⟨C,hC⟩ := (compact_laplacian hc).exists_bound_of_continuous (continuous_laplacian hφ)
  let F (y x : Space) : ℝ := laplacian φ x * (max (δ:ℝ) ‖x - y‖)⁻¹
  have hm (y x : Space) : 0 < max (δ:ℝ) ‖x - y‖ := lt_max_of_lt_left hp
  have he (y : Space) (hy : y ∈ Y) (x : Space) : laplacian φ x * ‖x - y‖⁻¹ = F y x := by
    by_cases hx : x ∈ tsupport φ
    · have h := hs y hy x hx
      rw [edist_comm,edist_nndist,ENNReal.coe_lt_coe,← NNReal.coe_lt_coe,coe_nndist,
        dist_eq_norm] at h
      simp only [F,max_eq_right h.le]
    · simp only [F,laplacian_eq_zero hx,zero_mul]
  have hF : Continuous fun p : Space × Space => F p.1 p.2 :=
    ((continuous_laplacian hφ).comp continuous_snd).mul
      ((continuous_const.max (continuous_snd.sub continuous_fst).norm).inv₀
        fun p => (hm p.1 p.2).ne')
  have hM (y x : Space) : |F y x| ≤ C * (δ:ℝ)⁻¹ := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr (hm y x))]
    exact mul_le_mul (hC x) (inv_anti₀ hp (le_max_left _ _)) (inv_pos.mpr (hm y x)).le
      ((norm_nonneg _).trans (hC x))
  have hz (y x : Space) (hx : (L:ℝ) ≤ ‖x‖) : F y x = 0 := by
    have h : x ∉ tsupport φ := fun h => hx.not_gt (mem_ball_zero_iff.mp (hL h))
    simp only [F,laplacian_eq_zero h,zero_mul]
  have h0 (y : Space) (hy : y ∈ Y) : ∫ x, F y x = 0 := by
    simp only [← he y hy]
    rw [integral_laplacian_inv hφ hc,
      image_eq_zero_of_notMem_tsupport (disjoint_left.mp hd hy),mul_zero]
  filter_upwards [family_sum_small hF hM hz hY h0 hε] with R hR y hy
  simp only [he y hy]
  exact hR y hy

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
