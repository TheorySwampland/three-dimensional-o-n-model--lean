module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Damage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Quiet

/-!
# Loss of the local readings after one further bridge

The full-clock susceptibility is controlled by the current panel
and the initial damage. This avoids an upper comparison for the
whole graph. The estimate after a further bridge works with every
start weight of bounded inflow.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory Filter QFTInfra.Foundation NonGaussian Bridge Bridge.Chain Threshold
open Height.Wave (Space)
open Long.Cone.State (Window)
open Relative (duration duration_pos)
open NearLeg (width)
open Long.Cone.Order (Medium load final final_one final_mono final_scale)
open Long.Cone.Calm (final_under)
open Arrival
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {κ : Space → ℝ}
    {ρ p C η : ℝ}

/-- The leg of a start weight to the panel. -/
def inflow (S : Arrival) (v : ℕ) (σ : S.I → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ a, σ a * ENNReal.ofReal (∑ b ∈ S.panel v, response S.graph S.q a b)

theorem inflow_scale (S : Arrival) (v : ℕ) (σ : S.I → ℝ≥0∞) {K : ℝ} (hK : 0 ≤ K) :
    ∑ a, σ a * ENNReal.ofReal (K * ∑ b ∈ S.panel v, response S.graph S.q a b) =
      ENNReal.ofReal K * inflow S v σ := by
  rw [inflow,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [ENNReal.ofReal_mul hK,mul_left_comm]

theorem active_sum {S : Arrival} {v : ℕ} (F : S.I → ℝ≥0∞) :
    ∑ x, ENNReal.ofReal (active v S x) * F x = ENNReal.ofReal (S.row v)⁻¹ * F S.a := by
  rw [Finset.sum_eq_single_of_mem S.a (Finset.mem_univ _) fun x _ hx => by
    rw [Arrival.active,ite_eq_right hx,ENNReal.ofReal_zero,zero_mul],Arrival.active,ite_eq_left rfl]

theorem active_inflow {S : Arrival} {v : ℕ} (hr : 0 < S.row v) :
    inflow S v (fun x => ENNReal.ofReal (active v S x)) = 1 := by
  rw [inflow,active_sum,← ENNReal.ofReal_mul (inv_pos.mpr hr).le]
  change ENNReal.ofReal ((S.row v)⁻¹ * S.row v) = 1
  rw [inv_mul_cancel₀ hr.ne',ENNReal.ofReal_one]

theorem inflow_load (S : Arrival) (v : ℕ) (σ : S.I → ℝ≥0∞) (hq : 0 ≤ S.q) :
    inflow S v σ = load S.graph σ [] (onPanel S v) S.q := by
  rw [← final_one _ hq, panel_law _ measurable_const, inflow]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun b _ => response_nonneg ..]
  exact Finset.sum_congr rfl fun b _ => (Marked.total_one _ hq _ _).symm

theorem mag_bound (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M)
    {S : Arrival} {v : ℕ} (hs : S.Ready M v) (hb : S.Bounds ν v) :
    mag S.graph S.q (S.panel v) ≤ 2 * Long.Margin.ceiling * Long.Margin.bulk ν v := by
  have hr (a : S.I) (ha : a ∈ S.panel v) : Chain.row S.graph S.q a (S.panel v) ≤
      2*(Critical.slidingConstant*32^2)*boxSum ν (2^v) := by
    refine le_trans (le_of_eq ?_) (frame_row hν hM hs hb a ha)
    exact Finset.sum_congr rfl fun b _ => response_comm _ _ _ _
  refine (Finset.sum_le_sum hr).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,panel_card hM hs,Long.Margin.ceiling,Long.Margin.bulk]
  push_cast
  ring

variable {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Filter ℕ}

def Second (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : ℝ)
    (v : ℕ → ℕ) (S : ℕ → Arrival) (𝒰 : Filter ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in 𝒰,
    timeMoment (S i).graph (S i).q ((S i).panel (v i)) ((S i).panel (v i))
      (duration ν p (v i)) 2 ≤ A * mag (S i).graph (S i).q ((S i).panel (v i))

def Shortage (ν : ProbabilityMeasure (SpinConfiguration 2))
    (v : ℕ → ℕ) (S : ℕ → Arrival) (𝒰 : Filter ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰,
    Chain.Projection.shortage (S i).graph (flat ((S i).panel (v i))) 1 ≤
      ε * Long.Margin.bulk ν (v i) ^ 2

theorem panel_loss_on (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M)
    (hS : ∀ i, (S i).Ready M (v i)) (hg : ∀ i, (S i).Bounds ν (v i))
    (hr : Shortage ν v S 𝒰) (htm : Second ν p v S 𝒰)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in 𝒰, ∀ a : (S i).I, (∑ b ∈ (S i).panel (v i), Marked.total (S i).graph (S i).q a b
      ((S i).fine ν p (v i))) ≤ ENNReal.ofReal (δ * Long.Margin.bulk ν (v i) *
        ∑ b ∈ (S i).panel (v i), response (S i).graph (S i).q a b) := by
  obtain ⟨A,hA,ha⟩ := htm
  have hc : 0 < 2*Long.Margin.ceiling+1 := by have := Long.Margin.ceiling_pos; positivity
  set c := 2*Long.Margin.ceiling+1
  let t := 3*A*c/δ
  have ht : 0 < t := by positivity
  obtain ⟨ε,hε,hε₁,hε₂⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ/3 ∧ (3+t)*(2*Real.sqrt (ε*(1+c))) ≤ δ/3 := by
    have hl : Tendsto (fun ε : ℝ => (3+t)*(2*Real.sqrt (ε*(1+c)))) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun ε : ℝ => (3+t)*(2*Real.sqrt (ε*(1+c))) := by fun_prop
      have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using this
    obtain ⟨ε,h₁,h₂,h₃⟩ := ((hl.eventually (gt_mem_nhds (show 0 < δ/3 by positivity))).and
      (((eventually_lt_nhds (show 0 < δ/3 by positivity)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).and self_mem_nhdsWithin)).exists
    exact ⟨ε,h₃,h₂.le,h₁.le⟩
  filter_upwards [he ε hε, hr ε hε, he 1 zero_lt_one, ha] with i h₁ hs h₀ h₂ a
  have hq := (hS i).nonneg
  have hQ := (hS i).upper
  have hb := Long.Margin.bulk_pos hν (v i)
  set b := Long.Margin.bulk ν (v i)
  have hbq := mag_bound hν hM (hS i) (hg i)
  have hmq : mag (S i).graph (S i).q ((S i).panel (v i)) ≤ c*b :=
    hbq.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le)
  have hm₁ : mag (S i).graph 1 ((S i).panel (v i)) ≤ c*b := by
    have h₃ := (damage_le_harm (S i).graph hQ _ _ _).trans (state_harm hν (hS i) zero_le_one h₀)
    have h₄ := div_nonneg (sub_nonneg.mpr (probe_mono (S i).graph hq hQ
      ((S i).panel (v i)) ((S i).panel (v i)))) (duration_pos hν p (v i)).le
    rw [damage] at h₃
    dsimp only [c,b]
    linarith only [hbq,h₃,h₄]
  have hh := state_harm hν (hS i) hε.le h₁
  have hh₀ := harm_nonneg (S i).graph hq hQ (duration_pos hν p (v i)) ((S i).panel (v i)) ((S i).panel (v i))
  have hT := h₂.trans (mul_le_mul_of_nonneg_left hmq hA.le)
  have hrow := row_nonneg (S i).graph (S i).q a ((S i).panel (v i))
  have hl := harm_after (S i).graph hq hQ (duration_pos hν p (v i)) ht ((S i).panel (v i)) hT a
  have hsqrt : Real.sqrt (Chain.Projection.shortage (S i).graph (flat ((S i).panel (v i))) 1 +
      mag (S i).graph 1 ((S i).panel (v i)) * harm (S i).graph ((S i).panel (v i)) ((S i).panel (v i))
        (duration ν p (v i)) (S i).q) ≤ Real.sqrt (ε*(1+c)) * b := by
    rw [← Real.sqrt_sq hb.le,← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul hm₁ hh hh₀ (by positivity : 0 ≤ c*b)
    linarith only [hs,this]
  have hTt : A*(c*b)/t = δ/3*b := by
    simp only [t]
    field_simp
  rw [total_fine hν hq hQ a]
  refine ENNReal.ofReal_le_ofReal (hl.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ hrow
  rw [hTt]
  have k₁ := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ (3+t)*2 by positivity)
  have k₂ := mul_le_mul_of_nonneg_right hε₂ hb.le
  have k₃ := mul_le_mul_of_nonneg_right hε₁ hb.le
  linarith only [hh,k₁,k₂,k₃]

theorem lost_on (hν : IsFreeBoundaryState betaChi ν) (hj : Harmonic.Limit.Joint ν η atTop v)
    (hη : 0 ≤ η) (hu : 𝒰 ≤ atTop) (hM : 16 ≤ M) (hρ : ρ < 16) (hC : 0 ≤ C)
    (hS : ∀ i, (S i).Ready M (v i)) (hg : ∀ i, (S i).Bounds ν (v i))
    (hr : Shortage ν v S 𝒰) (htm : Second ν p v S 𝒰)
    (hw : ∀ᶠ i in 𝒰, width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε) (hκ : Window κ ρ)
    {τ : ∀ i, (S i).I → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (ht : ∀ᶠ i in 𝒰, inflow (S i) (v i) (τ i) ≤ K)
    {f h : Space → ℝ} (hf : Window f ρ) (hh : Window h ρ) :
    Tendsto (fun i => final (S i).graph
      (τ i) []
        ((media hν v S (fun i => (hS i).nonneg) i).raw κ)
          ((media hν v S (fun i => (hS i).nonneg) i).lost ρ f h) (S i).q) 𝒰 (𝓝 0) := by
  obtain ⟨A,hA,ha⟩ := Local.lost_damage (M := M) (p := p) hν hρ hC hf hh
  obtain ⟨B,hB,hb⟩ := Long.Cone.Order.Window.bounded hκ
  have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left hu
  set m := Harmonic.Volume.mass ν atTop v 1
  have hm : ∀ᶠ i in 𝒰, boxSum ν (2^(v i)) ≤ (m+1) * (((2:ℝ)^(v i))^3 * axial ν (2^(v i))) := by
    filter_upwards [hmass.eventually (gt_mem_nhds (lt_add_one m))] with i hi
    exact ((div_lt_iff₀ (mul_pos (by positivity) (axial_pos hν _))).mp hi).le
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let D : ℝ≥0∞ := ENNReal.ofReal (B*(A*(m+1))) * K + 1
  have hD : D ≠ ⊤ := by simp [D,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK]
  have hD₀ : D ≠ 0 := by simp [D]
  let θ := min 1 (ε/D)
  have hθ : θ ≠ ⊤ := (min_lt_of_left_lt ENNReal.one_lt_top).ne
  have hθ₀ : 0 < θ.toReal := ENNReal.toReal_pos (lt_min one_pos (ENNReal.div_pos hε.ne' hD)).ne' hθ
  filter_upwards [hw, hm, panel_loss_on hν hM hS hg hr htm he hθ₀, ht] with i h₁ h₂ h₃ hload
  have hq := (hS i).nonneg
  have hU : 0 < axial ν (2^(v i)) := axial_pos hν _
  have hV : (0:ℝ) < ((2:ℝ)^(v i))^3 := by positivity
  have hX := boxSum_pos hν (2^(v i))
  have hfm : Measurable ((S i).fine ν p (v i)) := measurable_fine
  let σ := τ i
  let a₀ := A / ((((2:ℝ)^(v i))^3)^2 * axial ν (2^(v i)))
  have ha₀ : 0 ≤ a₀ := by positivity
  have hunit : a₀ * (θ.toReal * Long.Margin.bulk ν (v i)) ≤ A*(m+1) * θ.toReal := by
    have hb' : Long.Margin.bulk ν (v i) = ((2:ℝ)^(v i))^3 * boxSum ν (2^(v i)) := by
      rw [Long.Margin.bulk]; push_cast; rfl
    have : a₀ * (θ.toReal * Long.Margin.bulk ν (v i)) =
        A * θ.toReal * (boxSum ν (2^(v i)) / (((2:ℝ)^(v i))^3 * axial ν (2^(v i)))) := by
      rw [hb']; simp only [a₀]; field_simp
    rw [this]
    have h₄ := (div_le_iff₀ (mul_pos hV hU)).mpr h₂
    have := mul_le_mul_of_nonneg_left h₄ (mul_nonneg hA hθ₀.le)
    linarith only [this]
  calc _ ≤ ENNReal.ofReal B * final (S i).graph σ [] (onPanel (S i) (v i))
        ((media hν v S (fun i => (hS i).nonneg) i).lost ρ f h) (S i).q :=
        final_under (S i).graph (Medium.measurable_lost _ f h) (raw_panel hρ hκ hb)
    _ ≤ ENNReal.ofReal B * final (S i).graph σ [] (onPanel (S i) (v i))
        (fun r => ENNReal.ofReal a₀ * (S i).fine ν p (v i) r) (S i).q :=
        mul_le_mul_right (final_mono _ hq fun r h₀ h₁' => ha (S i) (v i) (hS i) h₁ r h₀ h₁') _
    _ = ENNReal.ofReal B * (ENNReal.ofReal a₀ * ∑ a, σ a * ∑ b ∈ (S i).panel (v i),
          Marked.total (S i).graph (S i).q a b ((S i).fine ν p (v i))) := by
        rw [final_scale _ hfm,panel_law _ hfm]
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal a₀ * ∑ a, σ a * ENNReal.ofReal (θ.toReal *
          Long.Margin.bulk ν (v i) * ∑ b ∈ (S i).panel (v i), response (S i).graph (S i).q a b)) := by
        gcongr with a _
        exact h₃ a
    _ = ENNReal.ofReal B * (ENNReal.ofReal (a₀ * (θ.toReal * Long.Margin.bulk ν (v i))) *
          ∑ a, σ a * ENNReal.ofReal (∑ b ∈ (S i).panel (v i), response (S i).graph (S i).q a b)) := by
        have hn : 0 ≤ θ.toReal * Long.Margin.bulk ν (v i) := mul_nonneg hθ₀.le (Long.Margin.bulk_pos hν _).le
        rw [ENNReal.ofReal_mul ha₀,mul_assoc (ENNReal.ofReal a₀),Finset.mul_sum
          (a := ENNReal.ofReal (θ.toReal * Long.Margin.bulk ν (v i)))]
        refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun a _ => ?_))
        rw [ENNReal.ofReal_mul hn,mul_left_comm]
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (A*(m+1) * θ.toReal) * K) :=
        mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal hunit) hload) _
    _ = ENNReal.ofReal (B*(A*(m+1))) * K * θ := by
        rw [ENNReal.ofReal_mul' hθ₀.le,ENNReal.ofReal_toReal hθ,ENNReal.ofReal_mul hB.le]
        ring
    _ ≤ D * (ε/D) := mul_le_mul' le_self_add (min_le_right _ _)
    _ ≤ ε := ENNReal.mul_div_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
