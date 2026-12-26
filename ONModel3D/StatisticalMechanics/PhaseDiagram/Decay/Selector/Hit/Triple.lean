module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Second
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Move
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State
import Mathlib.Tactic

/-! The base of the magnetic moments with one double label. The normalized
three-point function, including coincident ordinary labels, is bounded away
from the root. Dominated convergence gives its limit for an arbitrary single
window, plateau/hit.md following (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Far (square square_nonneg)
open scoped ComplexConjugate

variable {X Y : SpinConfiguration N → ℂ} {a b : ℝ}

open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner point)

variable {l u : Fin 3 → ℝ} {ψ f : Space → ℝ} {L R : ℕ}

open Chain (sample newton)
open Duration (Window)

open Chain (coefficient)
open Metric

variable {w : Window} {p : ℕ}

/-- Each ordinary label is integrated on the lattice at the corner of a cell. -/
def integrand (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (f : Space → ℝ)
    (R : ℕ) (u v : Site) : ℝ :=
  f (point R u) * f (point R v) * (Chain.mean i j ν R
    [.site true u, .site true v, .pole false 0] / (2 * coefficient i j ν R))

def integrandOn (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (f : Space → ℝ)
    (R : ℕ) (q : Space × Space) : ℝ :=
  integrand i j ν f R (corner R q.1) (corner R q.2)

theorem measurable_integrand (R : ℕ) : Measurable (integrandOn i j ν f R) :=
  (measurable_of_countable (Function.uncurry (integrand i j ν f R))).comp
    (((Tensor.measurable_corner R).comp measurable_fst).prodMk
      ((Tensor.measurable_corner R).comp measurable_snd))

theorem integrand_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hr : Chain.IsFree i j ν)
    (hf : Continuous f) (hc : HasCompactSupport f) (ho : (0 : Space) ∉ tsupport f) :
    ∃ F : Space × Space → ℝ, Integrable F ((volume : Measure Space).prod volume) ∧
      ∀ᶠ R : ℕ in atTop, ∀ q, ‖integrandOn i j ν f R q‖ ≤ F q := by
  obtain ⟨d, hd, hg⟩ := Metric.isOpen_iff.mp (isClosed_tsupport f).isOpen_compl 0 ho
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hf
  obtain ⟨D, hD⟩ := hc.isBounded.exists_norm_le
  let K := closedBall (0 : Space) (D + 2)
  have hK : IsCompact (K ×ˢ K) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let a := min (d / 2) 1
  have ha : 0 < a := by positivity
  obtain ⟨C, hC, ht⟩ := Chain.triple_bound h hij (hr.regular h hij) ha (min_le_right _ _)
  obtain ⟨c, _, hcp, hα⟩ := hr.positive h hij
  let B := |A| * |A| * (C / (2 * c))
  refine ⟨(K ×ˢ K).indicator fun _ => B, (continuous_const.continuousOn.integrableOn_compact hK
    ).integrable_indicator hK.measurableSet, ?_⟩
  filter_upwards [ht, hα, eventually_ge_atTop 1] with R htR hcR hR q
  by_cases hq : integrandOn i j ν f R q = 0
  · rw [hq, norm_zero]
    exact indicator_nonneg (fun _ _ => by dsimp only [B]; positivity) _
  have hsite (x : Space) (hx : f (point R (corner R x)) ≠ 0) :
      x ∈ K ∧ a * R ≤ QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.radius (corner R x) := by
    have hs := subset_tsupport f hx
    have h1 : d ≤ ‖point R (corner R x)‖ := le_of_not_gt
      fun h1 => hg (mem_ball_zero_iff.mpr h1) hs
    have h2 := Chain.norm_point_radius hR (corner R x)
    constructor
    · rw [show K = closedBall (0 : Space) (D + 2) from rfl, mem_closedBall_zero_iff]
      have h3 := norm_sub_norm_le x (point R (corner R x))
      rw [norm_sub_rev] at h3
      linarith [hD _ hs, Tensor.norm_corner_le hR x, div_le_self (by norm_num : (0:ℝ) ≤ 2)
        (by exact_mod_cast hR : (1 : ℝ) ≤ R)]
    · have h3 : 2 * a ≤ ‖point R (corner R x)‖ := by linarith [show a ≤ d / 2 from min_le_left _ _]
      linarith [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) R)]
  obtain ⟨h1, h2⟩ := hsite q.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hq))
  obtain ⟨h3, h4⟩ := hsite q.2 (right_ne_zero_of_mul (left_ne_zero_of_mul hq))
  rw [indicator_of_mem (show q ∈ K ×ˢ K from ⟨h1, h3⟩), integrandOn, integrand,
    norm_mul, norm_mul, Real.norm_eq_abs (r := _ / _), abs_of_nonneg]
  · refine mul_le_mul (mul_le_mul ((hA _).trans (le_abs_self _))
      ((hA _).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)) ?_ (by
        exact div_nonneg (Chain.mean_triple_nonneg h hij _ _ _ _)
          (mul_nonneg zero_le_two (hcp.le.trans hcR.1))) (by positivity)
    exact (div_le_div_of_nonneg_right (htR _ _ h2 h4)
      (mul_nonneg zero_le_two (hcp.le.trans hcR.1))).trans
        (div_le_div_of_nonneg_left hC.le (by positivity) (mul_le_mul_of_nonneg_left hcR.1 zero_le_two))
  · exact div_nonneg (Chain.mean_triple_nonneg h hij _ _ _ _)
      (mul_nonneg zero_le_two (hcp.le.trans hcR.1))

theorem integrand_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hr : Chain.IsFree i j ν)
    (hf : Continuous f) :
    ∀ᵐ q : Space × Space ∂(volume : Measure Space).prod volume,
      Tendsto (fun R => integrandOn i j ν f R q) atTop
        (𝓝 (f q.1 * ‖q.1‖⁻¹ * (f q.2 * ‖q.2‖⁻¹))) := by
  obtain ⟨c, _, hc, hα⟩ := hr.positive h hij
  filter_upwards [Chain.ae_generic] with q hq
  have h1 := Chain.triple_point h hij (hr.regular h hij) (hr.null h hij) (hr.expansion h hij)
    (fun a => (hq a).1) (fun a => (hq a).2.1) (fun a => (hq a).2.2)
  have h2 : IsBoundedUnder (· ≤ ·) atTop
      ((fun x : ℝ => ‖x‖) ∘ fun R => (2 * coefficient i j ν R)⁻¹) := by
    refine ⟨(2 * c)⁻¹, ?_⟩
    rw [eventually_map]
    filter_upwards [hα] with R hR
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_inv]
    exact inv_anti₀ (by positivity) ((mul_le_mul_of_nonneg_left hR.1 zero_le_two).trans (le_abs_self _))
  have h3 := (h1.zero_mul_isBoundedUnder_le h2).add_const (‖q.1‖⁻¹ * ‖q.2‖⁻¹)
  rw [zero_add] at h3
  have hx (x : Space) : Tendsto (fun R => f (point R (corner R x))) atTop (𝓝 (f x)) :=
    (hf.tendsto _).comp (Chain.point_corner_limit tendsto_id x)
  rw [show f q.1 * ‖q.1‖⁻¹ * (f q.2 * ‖q.2‖⁻¹) = f q.1 * f q.2 * (‖q.1‖⁻¹ * ‖q.2‖⁻¹) by ring]
  refine (((hx q.1).mul (hx q.2)).mul h3).congr' ?_
  filter_upwards [hα] with R hR
  have hαR := hc.trans_le hR.1
  simp only [integrandOn, integrand, Chain.read, List.map_cons, List.map_nil, Chain.Piece.atom,
    Chain.corner_zero, Chain.Atom.site]
  field_simp
  ring

theorem integrand_mass (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hs : tsupport f ⊆ ball 0 L) (hR : 1 ≤ R)
    (hi : Integrable (integrandOn i j ν f R) ((volume : Measure Space).prod volume)) :
    Graph.State.mass i j ν (sample R L f) {Duration.unit 0, Duration.unit 0} /
      (double i j ν R * axial i j ν R * coefficient i j ν R) =
        ∫ q, integrandOn i j ν f R q ∂(volume : Measure Space).prod volume := by
  let w := sample R L f
  have hB : w.support ⊆ box (L * R) := fun _ hx => (Chain.sample_support hx).1
  have h0 (x : Site) (hx : x ∉ box (L * R)) : f (point R x) = 0 := by
    have h1 := Finsupp.notMem_support_iff.mp (mt (@hB x) hx)
    rw [show w = sample R L f from rfl, Chain.sample_eq hR hs, div_eq_zero_iff] at h1
    have : (0:ℝ) < R := by exact_mod_cast hR
    exact h1.resolve_right (by positivity)
  have h1 := Chain.sum_pair hR (box (L * R)) (F := integrand i j ν f R)
    (fun u hu v => by simp [integrand, h0 u hu]) (fun u v hv => by simp [integrand, h0 v hv]) hi
  have h2 : Graph.State.mass i j ν w {Duration.unit 0, Duration.unit 0} = Duration.arm i j ν w 2 := by
    simp [Graph.State.mass, Duration.arm, Duration.row, Multiset.replicate_succ]
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  rw [h2, Leg.arm_two w hB]
  refine mul_left_cancel₀ (by positivity : (R:ℝ) ^ 6 ≠ 0) ?_
  unfold integrandOn
  rw [← h1, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [w, Chain.sample_eq hR hs, integrand, Chain.mean_triple h hij]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  field_simp

/-- Base magnetic moment in the presence of the normalized double label. -/
theorem triple_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hr : Chain.IsFree i j ν)
    (hf : Continuous f) (hs : tsupport f ⊆ ball 0 L) (ho : (0 : Space) ∉ tsupport f) :
    Tendsto (fun R => Graph.State.mass i j ν (sample R L f) {Duration.unit 0, Duration.unit 0} /
      (double i j ν R * axial i j ν R * coefficient i j ν R)) atTop (𝓝 (newton f 0 ^ 2)) := by
  obtain ⟨F, hi, hb⟩ := integrand_bound h hij hr hf (compact_of_inside hs) ho
  have ht := tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun R => (measurable_integrand R).aestronglyMeasurable)
    (hb.mono fun _ hR => .of_forall hR) hi (integrand_limit h hij hr hf)
  rw [integral_prod_mul (fun x => f x * ‖x‖⁻¹) (fun x => f x * ‖x‖⁻¹), ← sq] at ht
  have he : newton f 0 = ∫ x, f x * ‖x‖⁻¹ := by simp [newton]
  rw [he]
  refine ht.congr' ?_
  filter_upwards [hb, eventually_ge_atTop 1] with R hR h1
  exact (integrand_mass h hij hs h1
    (hi.mono' (measurable_integrand _).aestronglyMeasurable (.of_forall hR))).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
