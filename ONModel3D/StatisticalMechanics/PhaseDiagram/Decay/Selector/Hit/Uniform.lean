module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Rectangle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Input
import Mathlib.Tactic

/-! The fixed-box statement gives a bound at every root in a separated compact
annulus. The trial function for one tube is admissible on all sufficiently close
translates. This yields the uniformity needed to sum over the possible roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (point corner)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable {δ : ℝ} {z : Space} {i j : Fin N}

theorem uniform_eventually {K : Set Space} (hK : IsCompact K) {P : ℕ → Space → Prop}
    (h : ∀ z ∈ K, ∃ U ∈ 𝓝 z, ∀ᶠ n in atTop, ∀ x ∈ U, P n x) :
    ∀ᶠ n in atTop, ∀ z ∈ K, P n z := by
  classical
  have he : ∀ z, ∃ U ∈ 𝓝 z, z ∈ K → ∀ᶠ n in atTop, ∀ x ∈ U, P n x := by
    intro z
    by_cases hz : z ∈ K
    · obtain ⟨U, hU, hp⟩ := h z hz
      exact ⟨U, hU, fun _ => hp⟩
    · exact ⟨univ, univ_mem, fun hz' => (hz hz').elim⟩
  choose U hU hp using he
  obtain ⟨T, hT, hcov⟩ := hK.elim_nhds_subcover U fun z _ => hU z
  filter_upwards [eventually_all_finite T.finite_toSet |>.mpr fun z hz => hp z (hT z hz)] with n hn x hx
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcov hx)
  exact hn z hz x hxz

theorem tube_near (z : Space) (δ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 z, rect (Tube.low x δ) (Tube.high x δ) ⊆
      rect (fun a => Tube.low z δ a - r) (fun a => Tube.high z δ a + r) := by
  filter_upwards [Metric.ball_mem_nhds z hr] with x hx y hy a
  have ha := (PiLp.norm_apply_le (x - z) a).trans_lt (mem_ball_iff_norm.mp hx)
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at ha
  have hb := hy a
  fin_cases a <;> simp [Tube.low, Tube.high] at ha hb ⊢ <;> constructor <;> linarith

theorem tube_move (δ : ℝ) {R : ℕ} (s x : Site)
    (h : ∀ a, Tube.low z δ a ≤ point R s a ∧ point R s a ≤ Tube.high z δ a) :
    point R (s - x) ∈ rect (Tube.low (z - point R x) δ) (Tube.high (z - point R x) δ) := by
  rw [Tensor.point_sub]
  intro a
  have ha := h a
  fin_cases a <;> simp [Tube.low, Tube.high] at ha ⊢ <;> constructor <;> linarith

theorem tube_open (hδ : 0 < δ) (z : Space) (a : Fin 3) : Tube.low z δ a < Tube.high z δ a := by
  have := Real.sqrt_pos.mpr hδ
  fin_cases a <;> simp [Tube.low, Tube.high] <;> linarith

theorem uniform_box {h : Threshold.BoundaryState β ν} (hp : Chain.Positive i j ν)
    (hb : BoxBound h i j) (hδ : 0 < δ) {K : Set Space} (hK : IsCompact K)
    {F : Space → ℝ} (hc : ContinuousOn F K)
    (hT : ∀ z ∈ K, ∃ ψ, Trial (Tube.low z δ) (Tube.high z δ) ψ ∧ cost ψ ≤ F z)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ R : ℕ in atTop, ∀ z ∈ K, ∀ (x : Site) (S : Finset Site),
      (∀ s ∈ S, point R (s - x) ∈ rect (Tube.low z δ) (Tube.high z δ)) →
        ∀ᶠ k in atTop, weight h i j x S k / double i j ν R ≤ Chain.coefficient i j ν R * F z + η := by
  obtain ⟨a, b, ha, hp'⟩ := hp
  have hbp : 0 < b := by
    obtain ⟨R, hR⟩ := hp'.exists
    exact ha.trans_le (hR.1.trans hR.2)
  suffices hev : ∀ᶠ R : ℕ in atTop, ∀ z ∈ K, z ∈ K → ∀ (x : Site) (S : Finset Site),
      (∀ s ∈ S, point R (s - x) ∈ rect (Tube.low z δ) (Tube.high z δ)) →
        ∀ᶠ k in atTop, weight h i j x S k / double i j ν R ≤ Chain.coefficient i j ν R * F z + η from
    hev.mono fun _ h z hz => h z hz hz
  refine uniform_eventually hK fun z hz => ?_
  obtain ⟨ψ, hψ, hE⟩ := hT z hz
  obtain ⟨O, hO, hB, h0, he⟩ := hψ.region
  obtain ⟨r, hr, hu⟩ := extend_rect (fun k => (tube_open hδ z k).le) hO hB
  let l (k) := Tube.low z δ k - r
  let u (k) := Tube.high z δ k + r
  have hC : ∀ᶠ z' in 𝓝 z, z' ∈ K → cost ψ - η / 2 / b < F z' := by
    rw [← eventually_nhdsWithin_iff]
    exact (hc z hz).eventually (lt_mem_nhds ((sub_lt_self _ (by positivity)).trans_le hE))
  have hψ' : Trial l u ψ := ⟨hψ.smooth, hψ.compact, O, hO, hu, h0, he⟩
  have hlu (k) : l k < u k := by
    dsimp only [l, u]
    linarith [tube_open hδ z k]
  refine ⟨_, Filter.eventually_iff.mp (hC.and (tube_near z δ hr)), ?_⟩
  filter_upwards [hb l u hlu ψ hψ' _ (half_pos hη), hp'] with R hR hα z' hz' hzK x S hS
  have h1 : cost ψ - F z' ≤ η / 2 / b := by linarith [hz'.1 hzK]
  have h2 := mul_le_mul_of_nonneg_left h1 (ha.le.trans hα.1)
  have h3 := mul_le_mul_of_nonneg_right hα.2 (show 0 ≤ η / 2 / b by positivity)
  rw [mul_div_cancel₀ _ hbp.ne'] at h3
  filter_upwards [hR x S fun s hs => hz'.2 (hS s hs)] with k hk
  linarith

/-- The tube estimate, uniform on all separated translates. -/
theorem tube_of_box {h : Threshold.BoundaryState β ν} (hp : Chain.Positive i j ν)
    (hb : BoxBound h i j) : TubeBound h i j := by
  intro D d ε hd hε
  let K := Metric.closedBall (0 : Space) D ∩ {x : Space | d ≤ ‖x‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  filter_upwards [Tube.tube_energy D d ε hd hε, self_mem_nhdsWithin] with δ hT hδ η hη
  let F (z : Space) := (1 + ε) * (√δ / Real.log (1 / δ)) * ‖z‖⁻¹ ^ 2
  have hf : ContinuousOn F K := continuousOn_const.mul
    ((continuous_norm.continuousOn.inv₀ fun z (hz : z ∈ K) => (hd.trans_le hz.2).ne').pow 2)
  have ht (z) (hz : z ∈ K) : ∃ ψ, Trial (Tube.low z δ) (Tube.high z δ) ψ ∧ cost ψ ≤ F z := by
    have hT' := hT z 0
    rw [zero_sub, norm_neg] at hT'
    obtain ⟨ψ, O, hO, hB, hs, hc, h0, he, hE⟩ := hT' (mem_closedBall_zero_iff.mp hz.1) hz.2
    exact ⟨ψ, ⟨hs, hc, O, hO, hB, h0, he⟩, hE⟩
  filter_upwards [uniform_box hp hb hδ hK hf ht hη] with R hR z x hx hx' S hS
  rw [norm_sub_rev] at hx hx' ⊢
  exact hR (z - point R x) ⟨mem_closedBall_zero_iff.mpr hx, hx'⟩ x S
    fun s hs => tube_move δ s x (hS s hs)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
