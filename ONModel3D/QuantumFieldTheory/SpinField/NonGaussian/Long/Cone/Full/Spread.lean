module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Mean

/-! Along a joint limit the endpoints of the row are spread over the lattice. A set of small relative volume in the frame carries a small part of the row, uniformly in the arrival state. The mean value comparison needs only the two-point function in the frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Bridge Bridge.Prediction Threshold State
open Harmonic (Limit.Joint)
open Relative.Probe (frame)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ} {v : ℕ → ℕ} {B M n : ℕ}

theorem index_point (n : ℕ) (x : Site) : Harmonic.Spatial.index n (Harmonic.Spatial.point n x) = x := by
  funext i
  simp [Harmonic.Spatial.index,Harmonic.Spatial.point,ConstructiveQFT.Model.Ising3D.ScalingLimit.translationSite,
    ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint,mul_div_cancel_left₀ _ (Harmonic.Spatial.unit_pos n).ne']

/-- Away from a small box the two-point function is of the order of its axial value. -/
theorem outer (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ x : Site, x ∉ box (2^(v i-n)) →
      twoPoint ν x ≤ C * axial ν (2^(v i)) := by
  obtain ⟨C,hC,hd⟩ := Harmonic.Volume.dominates h hη
  refine ⟨1+C*(2:ℝ)^(2*n),by positivity,?_⟩
  filter_upwards [hd,h.grows.eventually_ge_atTop n] with i hi hn x hx
  have hr : ((2:ℝ)^n)⁻¹ < ‖Harmonic.Spatial.point (v i) x‖ := by
    rw [Harmonic.Volume.snap_norm,lt_div_iff₀ (by positivity),inv_mul_eq_div,div_lt_iff₀ (by positivity)]
    rw [Critical.mem_box_norm,not_le,Nat.cast_pow,Nat.cast_two] at hx
    calc
      (2:ℝ)^(v i) = 2^(v i-n) * 2^n := by rw [← pow_add,Nat.sub_add_cancel hn]
      _ < _ := mul_lt_mul_of_pos_right hx (by positivity)
  have hz : Harmonic.Spatial.point (v i) x ≠ 0 := by
    intro h0
    rw [h0,norm_zero] at hr
    exact absurd hr (by have : (0:ℝ) < ((2:ℝ)^n)⁻¹ := by positivity
                        exact this.not_gt)
  have hb := (le_abs_self _).trans (hi _ hz)
  have hp : 0 < axial ν (2^(v i)) := Harmonic.Pair.positive h.free .magnetic _
  rw [Harmonic.Volume.density,index_point,div_le_iff₀ hp] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ 1) hp.le)
  rw [div_le_iff₀ (by positivity)]
  have hs : 1 ≤ (2:ℝ)^(2*n) * ‖Harmonic.Spatial.point (v i) x‖^2 := by
    have h2 := pow_le_pow_left₀ (by positivity) hr.le 2
    rw [inv_pow,← pow_mul,mul_comm n 2,inv_le_iff_one_le_mul₀' (by positivity)] at h2
    exact h2
  calc
    C ≤ C * ((2:ℝ)^(2*n) * ‖Harmonic.Spatial.point (v i) x‖^2) := le_mul_of_one_le_right hC.le hs
    _ = _ := by ring

/-- The mass of small boxes, in units of the axial value. -/
theorem inner (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ᶠ i in atTop, boxSum ν (2^(v i-n)) ≤ ε * (((2:ℝ)^(v i))^3 * axial ν (2^(v i))) := by
  have hg := Harmonic.Volume.integrable_profile h hη 1
  have hz : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
  have hm : Tendsto (fun n : ℕ => Harmonic.Volume.mass ν atTop v (((2:ℝ)^n)⁻¹)) atTop (𝓝 0) := by
    have hv : Tendsto (fun n : ℕ => (volume.restrict (Metric.ball (0:QFTInfra.Foundation.Point 2) 1))
        (Metric.ball 0 (((2:ℝ)^n)⁻¹))) atTop (𝓝 0) := by
      have hc := ((ENNReal.continuous_ofReal.tendsto _).comp ((hz.const_mul 2).pow 3))
      rw [mul_zero,zero_pow three_ne_zero,ENNReal.ofReal_zero] at hc
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le)
        fun n => (Measure.restrict_apply_le _ _).trans_eq ?_
      rw [Real.volume_pi_ball _ (by positivity)]
      simp
    have hs := hg.tendsto_setIntegral_nhds_zero hv
    refine hs.congr fun n => ?_
    rw [Measure.restrict_restrict measurableSet_ball,Set.inter_eq_left.mpr
      (Metric.ball_subset_ball (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))]
    rfl
  obtain ⟨n,hn⟩ := (hm.eventually_lt_const hε).exists
  refine ⟨n,?_⟩
  have hl := Harmonic.Volume.tendsto_mass h hη (r := fun i => 2^(v i-n)) (t := ((2:ℝ)^n)⁻¹)
    (tendsto_const_nhds.congr' (by
      filter_upwards [h.grows.eventually_ge_atTop n] with i hi
      rw [Nat.cast_pow,Nat.cast_two,eq_div_iff (by positivity),inv_mul_eq_div,
        div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel hi]))
  filter_upwards [hl.eventually_lt_const hn] with i hi
  have hp : 0 < axial ν (2^(v i)) := Harmonic.Pair.positive h.free .magnetic _
  exact ((div_lt_iff₀ (by positivity)).mp hi).le

/-- Sets of small relative volume in the frame carry a small part of the row. -/
theorem sparse (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hB : Shrink ν B) (hM : B*16 ≤ M)
    (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ S : Arrival, S.Ready M (v i) →
      ∀ T ⊆ S.panel (v i), (T.card:ℝ) ≤ ρ * ((2:ℝ)^(v i))^3 →
        ∑ z ∈ T, response S.graph S.q S.a z ≤ ε * S.row (v i) := by
  obtain ⟨c,hc,hl⟩ := Harmonic.Pair.fixed_lower h .magnetic 32
  obtain ⟨n,hn⟩ := inner h hη (show 0 < ε*c/16 by positivity)
  obtain ⟨C,hC,hu⟩ := outer h hη n
  refine ⟨ε*c/(16*C),by positivity,?_⟩
  filter_upwards [hl,hn,hu] with i hl hn hu S hS T hT hc'
  have hA : 0 < axial ν (2^(v i)) := Harmonic.Pair.positive h.free .magnetic _
  have hV : 0 < ((2:ℝ)^(v i))^3 := by positivity
  obtain ⟨hf,hp⟩ := hS.intact.frame hB h.free hM
  have hq := hS.intact.upper
  have hlow (x z : ↥S.box) (hx : x ∈ S.panel (v i)) (hz : z ∈ S.panel (v i)) :
      c/2 * axial ν (2^(v i)) ≤ response S.graph S.q x z := by
    refine le_trans ?_ (hp.lower _ hx _ hz)
    have := hl _ (Relative.Probe.frame_span ((mem_observedSites _ _ _).mp hz) ((mem_observedSites _ _ _).mp hx))
    change c * axial ν (2^(v i)) ≤ twoPoint ν (x.val-z.val) at this
    linarith only [this]
  let D := ε*c/8 * (((2:ℝ)^(v i))^3 * axial ν (2^(v i)))
  have hup (w : ↥S.box) : ∑ z ∈ T, response S.graph S.q w z ≤ D := by
    classical
    rw [← Finset.sum_filter_add_sum_filter_not T fun z => z.val-w.val ∈ box (2^(v i-n))]
    have h₁ := (sum_response_le h.free hq w (s := T.filter fun z => z.val-w.val ∈ box (2^(v i-n)))
      fun z hz => (Finset.mem_filter.mp hz).2).trans hn
    have h₂ : ∑ z ∈ T.filter (fun z => z.val-w.val ∉ box (2^(v i-n))), response S.graph S.q w z ≤
        T.card * (C * axial ν (2^(v i))) := by
      refine (Finset.sum_le_card_nsmul _ _ (C * axial ν (2^(v i))) fun z hz => ?_).trans ?_
      · exact (response_le_twoPoint h.free hq w z).trans (hu _ (Finset.mem_filter.mp hz).2)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le ..)) (by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hc' (show 0 ≤ C * axial ν (2^(v i)) by positivity)
    have h₄ : ε*c/(16*C) * ((2:ℝ)^(v i))^3 * (C * axial ν (2^(v i))) =
        ε*c/16 * (((2:ℝ)^(v i))^3 * axial ν (2^(v i))) := by field_simp
    change _ ≤ ε*c/8 * _
    linarith only [h₁,h₂,h₃,h₄]
  have hD : 0 < D := by positivity
  have hm (x : ↥S.box) (hx : x ∈ S.panel (v i)) :
      c/2 * axial ν (2^(v i)) * (∑ z ∈ T, response S.graph S.q S.a z) ≤
        4 * D * response S.graph S.q S.a x :=
    Marked.mean (fun z hz => hp.clean _ (hT hz)) (hp.clean _ hx) (by positivity) hD.le
      (fun z hz => hlow x z hx (hT hz)) (fun w _ => hup w) S.a
  have hk : ((2:ℝ)^(v i))^3 ≤ (S.panel (v i)).card := by
    have he : Relative.points (S.panel (v i)) = frame S.o (v i) := by
      ext x
      rw [Relative.points,Finset.mem_image]
      exact ⟨fun ⟨z,hz,hx⟩ => hx ▸ (mem_observedSites _ _ _).mp hz,
        fun hx => ⟨⟨x,hf hx⟩,(mem_observedSites _ _ _).mpr hx,rfl⟩⟩
    rw [← Relative.Probe.points_card,he,frame,Relative.block_card]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega)) 3
  have hs := Finset.card_nsmul_le_sum _ _ _ hm
  rw [nsmul_eq_mul,← Finset.mul_sum] at hs
  have hr : 0 ≤ ∑ z ∈ T, response S.graph S.q S.a z := Finset.sum_nonneg fun _ _ => response_nonneg ..
  have hs' := (mul_le_mul_of_nonneg_right hk (mul_nonneg (show 0 ≤ c/2 * axial ν (2^(v i)) by positivity) hr)).trans hs
  have hz : 0 < ((2:ℝ)^(v i))^3 * (c/2 * axial ν (2^(v i))) := by positivity
  refine le_of_mul_le_mul_left ?_ hz
  calc
    _ = ((2:ℝ)^(v i))^3 * (c/2 * axial ν (2^(v i)) * ∑ z ∈ T, response S.graph S.q S.a z) := mul_assoc ..
    _ ≤ 4 * D * S.row (v i) := hs'
    _ = _ := by
      change 4 * (ε*c/8 * _) * _ = _
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
