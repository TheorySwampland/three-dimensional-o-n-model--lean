module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Final

/-! The readings at arrival states follow one potential. The remaining inputs are the local readings of the free state and of the arrival states, the mean time around the terminal vertex, and the calm of the marked time after a prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Bridge.Chain
open Critical Threshold
open Height.Wave (Space)
open State (Window Arrival place potential green)
open Relative (Pristine)
open NearLeg (width)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ → ℕ} {S : ℕ → Arrival} {M : ℕ}
  {𝒰 : Ultrafilter ℕ} {η ρ p α C₀ : ℝ} {G : Space → ℝ}

/-- Local inputs on arbitrarily large balls along some sequence of media. -/
def Whole (G : Space → ℝ) (α : ℝ) : Prop :=
  ∀ r : ℝ, ∃ (𝒰 : Ultrafilter ℕ) (M : ℕ → Medium) (C₀ ρ : ℝ) (κ : Space → ℝ),
    r < ρ ∧ Base κ ρ ∧ Local 𝒰 M G C₀ α r ρ

/-- The inputs at a sequence of arrival states: the local legs and marks have the limits of the
potential, the local bridges have mean time α around their ends, and the marked time is calm for the
local windows and for the active vertex. -/
structure Central (hν : IsFreeBoundaryState betaChi ν) (v : ℕ → ℕ) (S : ℕ → Arrival)
    (hq : ∀ i, 0 ≤ (S i).q) (𝒰 : Filter ℕ) (G : Space → ℝ) (C₀ α ρ : ℝ) : Prop where
  flat : Flat 𝒰 (media hν v S hq) G α ρ
  shells : Shells 𝒰 (media hν v S hq) G C₀ α 8 ρ
  middle : ∀ κ f, Window κ ρ → Window f ρ → Calm 𝒰 (media hν v S hq) ρ
    (fun i => (media hν v S hq i).spot κ) fun i => (media hν v S hq i).raw f
  ahead : ∀ f, Window f ρ → Calm 𝒰 (media hν v S hq) ρ (source hν v S hq)
    fun i => (media hν v S hq i).raw f
  behind : ∀ f, Window f ρ → Calm 𝒰 (media hν v S hq) ρ (fun i => (media hν v S hq i).raw f)
    (source hν v S hq)

/-- The terminal vertex has a limiting law of mass at most one. -/
theorem ended (hν : IsFreeBoundaryState betaChi ν) (hS : ∀ i, (S i).Ready M (v i)) :
    ∃ h : Measure Space, Flow.Ended ν v 𝒰 S h := by
  have hq (i : ℕ) : 0 ≤ (S i).q := (hS i).intact.nonneg
  have hcut := cut_window (show (8:ℝ) < 9 by norm_num)
  have hone (i : ℕ) : (media hν v S hq i).read (source hν v S hq i) [] (cut 8 9) ≤ 1 := by
    have h₁ : (media hν v S hq i).read (source hν v S hq i) [] (cut 8 9) ≤
        ENNReal.ofReal 1 * load (S i).graph (fun x => ENNReal.ofReal (active (v i) (S i) x)) []
          (Adaptive.onPanel (S i) (v i)) (S i).q :=
      load_scale (S i).graph (hq i) (raw_panel (by norm_num) hcut (cut_le 8 9))
    refine h₁.trans ?_
    rw [ENNReal.ofReal_one,one_mul,← final_one (S i).graph (hq i),source_law measurable_const]
    have ht (b : ↥(S i).box) : Marked.total (S i).graph (S i).q (S i).a b (fun _ => 1) =
        ENNReal.ofReal (response (S i).graph (S i).q (S i).a b) := Marked.total_one _ (hq i) _ _
    have hr := (hS i).row_pos
    simp only [ht]
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => response_nonneg ..,
      ← ENNReal.ofReal_mul (inv_pos.mpr hr).le]
    change ENNReal.ofReal (((S i).row (v i))⁻¹ * (S i).row (v i)) ≤ 1
    rw [inv_mul_cancel₀ hr.ne',ENNReal.ofReal_one]
  obtain ⟨k,hk,hk₁,_,hk₂⟩ := site_limit (𝒰 := 𝒰) (M := media hν v S hq)
    (fun i => (media hν v S hq i).pull (source hν v S hq i)) ENNReal.one_ne_top
    (show (8:ℝ) < 9 by norm_num) (.of_forall fun i => by
      rw [← (media hν v S hq i).read_pull _ (cut_nonneg 8 9)]
      exact hone i)
  refine ⟨k,hk₁,fun f hf => ?_⟩
  have ht := hk₂ f hf
  simp only [← fun i => (media hν v S hq i).read_pull (source hν v S hq i) hf.nonneg] at ht
  obtain ⟨B,_,hB⟩ := Window.bounded hf
  have hi : Integrable f k := (integrable_const B).mono' hf.continuous.measurable.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (hf.nonneg x)]; exact hB x)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hf.nonneg)] at ht
  have he (i : ℕ) : ENNReal.ofReal (Flow.reading (S i) ν (v i) [] f) =
      (media hν v S hq i).read (source hν v S hq i) [] f := by
    rw [reading_joint hν (hq i)]
    refine ((media hν v S hq i).joint_orders (active_nonneg (hS i).row_pos) (fun _ => hf.nonneg _)
      fun φ hφ => absurd hφ List.not_mem_nil).trans ?_
    simp only [List.permutations_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rfl
  have h₀ (i : ℕ) : 0 ≤ Flow.reading (S i) ν (v i) [] f := by
    rw [reading_joint hν (hq i)]
    exact (media hν v S hq i).joint_nonneg (active_nonneg (hS i).row_pos) (fun _ => hf.nonneg _)
      fun φ hφ => absurd hφ List.not_mem_nil
  have hr := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
  rw [ENNReal.toReal_ofReal (integral_nonneg hf.nonneg)] at hr
  refine hr.congr fun i => ?_
  rw [Function.comp_apply,← he,ENNReal.toReal_ofReal (h₀ i)]

/-- The local input at arrival states, with the bounds supplied by the relative time estimates. -/
theorem Central.nested {hν : IsFreeBoundaryState betaChi ν} (hS : ∀ i, (S i).Ready M (v i))
    (h : Central hν v S (fun i => (hS i).intact.nonneg) 𝒰 G C₀ α ρ)
    (hj : Harmonic.Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hu : (𝒰 : Filter ℕ) ≤ atTop)
    (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16)
    (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i))) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ᶠ i in (𝒰 : Filter ℕ), width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i))) :
    Local 𝒰 (media hν v S fun i => (hS i).intact.nonneg) G C₀ α 8 ρ ∧
      Start 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ
        (source hν v S fun i => (hS i).intact.nonneg) := by
  have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left hu
  set D := Harmonic.Volume.mass ν atTop v 1 + 1
  have hbox : ∀ᶠ i in (𝒰 : Filter ℕ), boxSum ν (2^(v i)) ≤
      D * (((2:ℝ)^(v i))^3 * axial ν (2^(v i))) := by
    filter_upwards [hmass.eventually (gt_mem_nhds (lt_add_one _))] with i hi
    exact ((div_lt_iff₀ (mul_pos (by positivity) (Harmonic.Pair.positive hν .magnetic _))).mp hi).le
  constructor
  · refine ⟨h.flat,fun κ hκ => .of_calm (fun l f hl hf => ?_) (fun f hf => h.middle κ f hκ hf)
      fun f hf => (h.middle f κ hf hκ).spots,h.shells⟩
    obtain ⟨K,hK,hk⟩ := spot_bounded (p := p) hν hp hp' hM hρ hC hl hκ D
    obtain ⟨B,hB,hb⟩ := Window.bounded hf
    refine ⟨ENNReal.ofReal B * K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,?_⟩
    filter_upwards [hw,hbox] with i h₁ h₂
    exact (load_scale (S i).graph (hS i).intact.nonneg (raw_panel hρ hf hb)).trans
      (mul_le_mul_right (hk (S i) (v i) (hS i) (hpr i) h₁ h₂) _)
  · refine .of_calm (fun l f hl hf => ?_) h.ahead h.behind
    obtain ⟨K,hK,hk⟩ := source_bounded (p := p) hν hp hp' hM hρ hC hl
    obtain ⟨B,hB,hb⟩ := Window.bounded hf
    refine ⟨ENNReal.ofReal B * K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,?_⟩
    filter_upwards [hw] with i h₁
    exact (load_scale (S i).graph (hS i).intact.nonneg (raw_panel hρ hf hb)).trans
      (mul_le_mul_right (hk (S i) (v i) (hS i) (hpr i) h₁) _)

/-- The inputs which are still to be supplied for all joint limits and arrival states with boxes
which are wide enough at every scale. -/
def SuppliedAt (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) (p : ℝ) (r : State.Demand) (v : ℕ → ℕ) : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
  ∀ (S : ℕ → Arrival) (hS : ∀ i, (S i).Ready M (v i)), (∀ i, (S i).Wide r (v i)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰 : Filter ℕ), (S i).Small ν p (v i) ε) →
    ∃ α : ℝ, 0 < α ∧ Whole (clean (green ν v)) α ∧
      Full.Free ν v 𝒰 (potential α (green ν v)) α ∧
      ∃ C₀ ρ : ℝ, 8 < ρ ∧ ρ < 16 ∧
        Central hν v S (fun i => (hS i).intact.nonneg) 𝒰 (clean (green ν v)) C₀ α ρ

def Supplied (hν : IsFreeBoundaryState betaChi ν) (η : ℝ) (M : ℕ) (p : ℝ) : Prop :=
  ∃ r : State.Demand, r.Ample ∧ ∀ v : ℕ → ℕ, Harmonic.Limit.Joint ν η atTop v →
    SuppliedAt hν M p r v

def SuppliedOn (hν : IsFreeBoundaryState betaChi ν) (η : ℝ) (M : ℕ) (p : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ r : State.Demand, r.Ample ∧ ∀ v : ℕ → ℕ, Harmonic.Limit.Joint ν η atTop v →
    (∀ᶠ i in atTop, P (v i)) → SuppliedAt hν M p r v

/-- The readings at arrival states follow one potential once the inputs are supplied. -/
theorem followed_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hη' : η < 1/8) (hp : 0 ≤ p)
    (hp' : p < 3) (hM : 16 ≤ M) {B : ℕ} (hB : Bridge.Prediction.Shrink ν B) (hBM : B*16 ≤ M)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ᶠ i : ℕ in atTop, P i →
      width ν p i ≤ C * Qualification.amplitude ν (2^i)) (h : SuppliedOn hν η M p P) :
    Close.FollowedOn ν η M p P := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun v hj hv 𝒰 hu S hS hwd he => ?_⟩
  obtain ⟨α,hα,hwh,hfree,C₀,ρ,hρ,hρ',hc⟩ := h v hj hv 𝒰 hu S hS hwd he
  have hG := regular hj hη hη'
  have hwi : ∀ᶠ i in (𝒰 : Filter ℕ), width ν p (v i) ≤
      C * Qualification.amplitude ν (2^(v i)) := by
    filter_upwards [hu (hj.grows.eventually hw),hu hv] with i h₁ h₂ using h₁ h₂
  have hpr (i : ℕ) : Pristine ν (S i).q ((S i).panel (v i)) := ((hS i).intact.frame hB hν hBM).2
  obtain ⟨hloc,hsrc⟩ := hc.nested hS hj hη.le hu hp hp' hM hρ' hpr hC hwi
  obtain ⟨h₀,hh₀⟩ := ended (𝒰 := 𝒰) hν hS
  obtain ⟨k,hk⟩ := carried hν (fun i => (hS i).intact.nonneg) (fun i => (hS i).row_pos) hG hα hρ
    hloc hsrc
  refine ⟨α,hα,bridged_congr (clean_potential _ α) (bridged hG hα.le hwh),h₀,k,hh₀,hk,hfree,?_⟩
  exact inner_formula hν (fun i => (hS i).intact.nonneg) hG hα hρ hloc

theorem followed (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hη' : η < 1/8) (hp : 0 ≤ p)
    (hp' : p < 3) (hM : 16 ≤ M) {B : ℕ} (hB : Bridge.Prediction.Shrink ν B) (hBM : B*16 ≤ M)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ᶠ i : ℕ in atTop, Long.Profile.Selected ν η i →
      width ν p i ≤ C * Qualification.amplitude ν (2^i)) (h : Supplied hν η M p) :
    Close.Followed ν η M p :=
  by
    obtain ⟨r,hr,h⟩ := h
    obtain ⟨d,hd,hD⟩ := followed_on hν hη hη' hp hp' hM hB hBM hC hw
      ⟨r,hr,fun v hj _ => h v hj⟩
    exact ⟨d,hd,fun v hj => hD v hj hj.selected⟩

/-- For a vanishing fourth cumulant the clock units are comparable, with one depth for all wave
parameters. -/
theorem followed_of_supplied {F : Critical.Spacing → SpinConfiguration 2 → Field 2}
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) : ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ η : ℝ, 0 < η → η < 1/8 →
      ∃ p : ℝ, 0 ≤ p ∧ p < 3 ∧ (Supplied hν η M p → Close.Followed ν η M p) := by
  obtain ⟨B,hB⟩ := Bridge.Prediction.shrink hν
  refine ⟨max 16 (B*16),fun M hM η hη hη' => ?_⟩
  obtain ⟨p,C,hp,hp',hC,hb⟩ := Long.Profile.bounds hν hF hW hη hη'
  have hp₀ : 0 ≤ p := by linarith only [hp,hη']
  refine ⟨p,hp₀,hp',followed hν hη hη' hp₀ hp' ((le_max_left _ _).trans hM) hB
    ((le_max_right _ _).trans hM) hC.le ?_⟩
  filter_upwards [hb 0] with i hi hs
  simpa only [Nat.sub_zero,Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one] using
    (hi hs 0 le_rfl).charged

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
