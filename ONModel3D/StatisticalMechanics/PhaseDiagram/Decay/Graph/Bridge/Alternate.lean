module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Time
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Graph

/-! Alternating cuts of the first bridge, reconnect/transverse.md. The `2 l`-th moment of
a weighted time of the first bridge is at most `(2 l) !` times the full table with `l`
weighted double labels of each sign, in the presence of all other bridges and labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate
open StatisticalMechanics.LeeYang (mean partition)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (labels table)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge (Chain.Marks.congr Chain.Marks.below)
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
  (Reading Z act mix bare mix_apply measurable_act)
open QuantumFieldTheory.SpinField.Critical.Charge (coord Transverse spinProj)
open Duration Duration.Cut
open MvPolynomial (X C)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N} {k : ℕ}
  {u v : E → I} {J : E → ℝ} {G : (I → Transverse i j) → ℝ} {P M : Multiset (I → ℝ)}

/-- A test of the first bridge together with the squared radii left by all bridges. -/
theorem bridges_first (g : Bridge.Graph I E) (f h : Fin (k + 1) → I → ℝ) {D : (I → ℝ) → ℝ≥0∞}
    {B F : Reading I} (hD : Measurable D) (hB : Measurable B) (hF : Measurable F)
    (hm : ∀ r : I → ℝ, (∀ x, 0 < r x) → B r * vacancy g i j r = F r) :
    ∫⁻ T, D (T 0) * B (1 - total T) ∂bridges g i j f h =
      act (mix g (f 0) (h 0))
        (fun r => D (1 - r) * joint g k (Fin.tail f) (Fin.tail h) F r) 1 / vacancy g i j 1 := by
  have hJ := measurable_joint g k (Fin.tail f) (Fin.tail h) hF
  have hs : Measurable fun T : Fin (k + 1) → I → ℝ => D (T 0) * B (1 - total T) :=
    (hD.comp (measurable_pi_apply 0)).mul (hB.comp (measurable_const.sub (measurable_total _)))
  have hr : Measurable fun T : Fin (k + 1) → I → ℝ =>
      density g i j (total T) * (D (T 0) * B (1 - total T)) :=
    ((measurable_density g i j).comp (measurable_total _)).mul hs
  have ha : Measurable fun t : I → ℝ => D t * joint g k (Fin.tail f) (Fin.tail h) F (1 - t) :=
    hD.mul (hJ.comp (measurable_const.sub measurable_id))
  have hl := lintegral_raw g (f 0) (h 0) ha
  simp only [sub_sub_cancel] at hl
  rw [lintegral_bridges g f h hs, lintegral_free g f h hr, ← hl, div_eq_mul_inv,
    ← lintegral_mul_const _ ha]
  refine lintegral_congr_ae ?_
  filter_upwards [raw_below g (f 0) (h 0), raw_nonneg g (f 0) (h 0)] with t ht h₀
  have hc : Measurable fun T : Fin k → I → ℝ =>
      (below (1 - t)).indicator (fun s => F (1 - t - s)) (total T) :=
    (measurable_read hF (1 - t)).comp (measurable_total k)
  rw [joint_free g _ _ (q := 1 - t) hF (fun x => sub_pos.mpr (ht x)) (sub_le_self _ h₀),
    ← lintegral_const_mul _ hc, ← lintegral_mul_const _ (hc.const_mul _)]
  refine lintegral_congr fun T => ?_
  rw [Fin.cons_zero, total_cons, density]
  have hb : total T ∈ below (1 - t) ↔ t + total T ∈ below 1 :=
    forall_congr' fun x => lt_sub_iff_add_lt'
  by_cases hT : total T ∈ below (1 - t)
  · rw [indicator_of_mem hT, indicator_of_mem (hb.mp hT), sub_sub,
      ← hm (1 - (t + total T)) fun x => sub_pos.mpr (hb.mp hT x), div_eq_mul_inv]
    ring
  · rw [indicator_of_notMem hT, indicator_of_notMem (mt hb.mpr hT)]
    simp

/-- An arm that starts in a window is a sum of arms that start at a site. -/
theorem cuts_start (g : Bridge.Graph I E) (a : I → ℝ≥0) (h : I → ℝ) (F : Reading I) (n : ℕ)
    (f q : I → ℝ) :
    cuts g a h F n f q = ∑ y, ENNReal.ofReal (f y) * cuts g a h F n (Pi.single y 1) q := by
  cases n with
  | zero =>
    change act (mix g f h) F q = ∑ y, _ * act (mix g (Pi.single y 1) h) F q
    rw [mix_apply]
    exact Finset.sum_congr rfl fun y _ => by rw [single_mix]
  | succ n =>
    simp only [cuts, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [single_mix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [single_pair, mul_left_comm]

theorem cuts_window (g : Bridge.Graph I E) (a : I → ℝ≥0) (f : I → ℝ) {h : I → ℝ} (hh : 0 ≤ h)
    (p : Cut.Poly I) (l : ℕ) {q : I → ℝ} (hq : 0 ≤ q) :
    cuts g a h (Duration.Cut.value g p) (2 * l) f q ≤
      Duration.Cut.value g ((∑ x, C (f x).toNNReal * X (Sum.inl x)) *
        (Cut.outer (fun x => (h x).toNNReal) * (p * (plus a ^ l * minus a ^ l)))) q := by
  have hw : h = Duration.Cut.weight fun x => (h x).toNNReal :=
    funext fun x => (Real.coe_toNNReal _ (hh x)).symm
  rw [cuts_start, Finset.sum_mul, value_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mul_assoc, value_C]
  refine mul_le_mul_right ?_ _
  conv_lhs => rw [hw]
  exact cuts_le g a _ p l y hq

omit [DecidableEq I] in
/-- The normalized mixture of a polynomial at the squared radius one. -/
theorem poly_vacancy (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    (p : Cut.Poly I) :
    blend (flat I i j) (tilt (graph u v J hJ) G) (Duration.Cut.value (graph u v J hJ) p) 1 /
        vacancy (graph u v J hJ) i j 1 =
      ENNReal.ofReal (mean (exchange u v J) fun σ =>
        (Cut.planar (fun x => coord i j (σ x)) p).re * G fun x => (spinProj i j (σ x)).val) := by
  let c := scale i j ^ Fintype.card I
  have hc₀ : c ≠ 0 := pow_ne_zero _ (scale_ne_zero i j)
  have hc₁ : c ≠ ⊤ := ENNReal.pow_ne_top (scale_ne_top i j)
  have hz := LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)
  have h₁ := moment_flat (graph u v J hJ) hij hG h₀ p
  have h₂ := moment_flat (graph u v J hJ) hij (G := fun _ => 1) continuous_const
    (fun _ => zero_le_one) 1
  rw [show Duration.Cut.value (graph u v J hJ) 1 = Z _ from funext (value_one _)] at h₂
  have hp : moment (graph u v J hJ) hij (fun _ => 1) 1 = partition (N := N) (exchange u v J) := by
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change (Cut.planar (fun x => coord i j (σ x)) 1).re * 1 * _ = _
    rw [map_one, Complex.one_re, one_mul, one_mul]
    rfl
  rw [hp] at h₂
  change _ = c * vacancy (graph u v J hJ) i j 1 at h₂
  rw [← ENNReal.mul_div_mul_left _ _ hc₀ hc₁, ← h₂, ← h₁, ← ENNReal.ofReal_div_of_pos hz]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
