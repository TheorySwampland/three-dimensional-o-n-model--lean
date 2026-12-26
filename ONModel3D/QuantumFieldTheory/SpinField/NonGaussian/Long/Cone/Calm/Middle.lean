module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.After

/-! The loss of the local readings after a local bridge in the radii of an arrival state. The damage of these radii contains the loss of the two chain mass, so the shortage of the panel stays small although the intact region has a fixed depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Bridge.Chain
open Threshold
open Critical (Spacing)
open Height.Wave (Space)
open State (Window Arrival place Demand)
open Relative (Pristine duration duration_pos points)
open Relative.Probe (frame lifted_points)
open NearLeg (width)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Spacing → SpinConfiguration 2 → Field 2}
  {M : ℕ} {κ ψ : Space → ℝ} {ρ p C η : ℝ}

/-- One demand covers every fixed enlargement of a selected scale. -/
theorem exists_demand_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hq : Long.Profile.Quiet ν P) :
    ∃ r : Demand, r.Ample ∧ ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ v in atTop, P v →
      ∀ S : Arrival, S.Wide r (v+j) → ∀ D : Finset ↥S.box, points D = frame S.o (v+j) →
        Chain.Projection.shortage S.graph (flat D) 1 ≤ ε * Margin.bulk ν (v+j) ^ 2 := by
  obtain ⟨r,hr,hs⟩ := Demand.collect fun n v o Λ => ∀ D : Finset ↥Λ, points D = frame o v →
    Chain.Projection.shortage (freeGraph betaChi_pos.le Λ) (flat D) 1 ≤ 1/((n:ℝ)+1) * Margin.bulk ν v ^ 2
  refine ⟨r,hr,fun j ε hε => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [Margin.tiny_on hν hq j (show (0:ℝ) < 1/((n:ℝ)+1) by positivity),
    eventually_ge_atTop n] with v hv hnv hP S hS D hD
  exact (hs n (v+j) S.o S.box (hnv.trans (Nat.le_add_right v j)) hS (hv hP S.o) D hD).trans
    (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _))

/-- The shortage of the panel in the full box is small in every sufficiently large box. -/
theorem exists_demand (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) : ∃ r : Demand, r.Ample ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ v in atTop,
      ∀ S : Arrival, S.Wide r v → ∀ D : Finset ↥S.box, points D = frame S.o v →
        Chain.Projection.shortage S.graph (flat D) 1 ≤ ε * Margin.bulk ν v ^ 2 := by
  obtain ⟨r,hr,hs⟩ := exists_demand_on hν (Long.Profile.Quiet.of_vanishing hν hF hW (fun _ => True))
  exact ⟨r,hr,fun ε he => (hs 0 ε he).mono fun _ h => h trivial⟩

theorem fine_anti (hν : IsFreeBoundaryState betaChi ν) {Λ : Finset Site} {o : Site} {v : ℕ}
    {q r : ↥Λ → ℝ} (hr : 0 ≤ r) (h : r ≤ q) :
    Margin.fine ν p Λ o v q ≤ Margin.fine ν p Λ o v r :=
  ENNReal.ofReal_le_ofReal (harm_anti _ hr h (duration_pos hν p v) _ _)

/-- The damage of the initial radii is small when the final damage is. -/
theorem state_harm (hν : IsFreeBoundaryState betaChi ν) {S : Arrival} {v : ℕ} (hS : S.Ready M v)
    {ε : ℝ} (hε : 0 ≤ ε) (he : S.Small ν p v ε) :
    harm S.graph (S.panel v) (S.panel v) (duration ν p v) S.q ≤ ε * Margin.bulk ν v := by
  have hq := hS.intact.nonneg
  have hb := (Margin.bulk_pos hν v).le
  have hrow := hS.row_pos
  have h : S.loss ν p v ≤ ENNReal.ofReal (ε * Margin.bulk ν v * S.row v) := he
  have ht : S.loss ν p v = ENNReal.ofReal (outer S.graph S.q S.a (S.panel v)
    (harm S.graph (S.panel v) (S.panel v) (duration ν p v))) :=
      Margin.total_fine hν hq hS.intact.upper S.a
  rw [ht,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hm : outer S.graph S.q S.a (S.panel v) (fun _ => harm S.graph (S.panel v) (S.panel v) (duration ν p v) S.q) ≤
      outer S.graph S.q S.a (S.panel v) (harm S.graph (S.panel v) (S.panel v) (duration ν p v)) :=
    Finset.sum_le_sum fun b _ => see_mono S.graph hq S.a b continuous_const (continuous_harm ..)
      fun r h₀ h₁ => harm_anti S.graph h₀ h₁ (duration_pos hν p v) _ _
  rw [outer_const S.graph hq] at hm
  have hrw : Chain.row S.graph S.q S.a (S.panel v) = S.row v := rfl
  rw [hrw] at hm
  refine le_of_mul_le_mul_left ?_ hrow
  linarith only [hm,h]

variable {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Filter ℕ}

/-- The mean damage after one more bridge from any vertex to the panel. -/
theorem panel_loss_on (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    {r : Demand} (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, ∀ S : Arrival, S.Wide r (v i) →
      ∀ D : Finset ↥S.box, points D = frame S.o (v i) →
        Chain.Projection.shortage S.graph (flat D) 1 ≤ ε * Margin.bulk ν (v i) ^ 2)
    (hS : ∀ i, (S i).Ready M (v i)) (hwd : ∀ i, (S i).Wide r (v i))
    (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in 𝒰, ∀ a : ↥(S i).box, (∑ b ∈ (S i).panel (v i), Marked.total (S i).graph (S i).q a b
      (Margin.fine ν p (S i).box (S i).o (v i))) ≤ ENNReal.ofReal (δ * Margin.bulk ν (v i) *
        ∑ b ∈ (S i).panel (v i), response (S i).graph (S i).q a b) := by
  obtain ⟨A,hA,ha⟩ := window_moment hν hp hp' 5 2
  have hc := Margin.ceiling_pos
  set c := Margin.ceiling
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
  filter_upwards [he ε hε,hr ε hε] with i h₁ h₂ a
  have hq := (hS i).intact.nonneg
  have hQ := (hS i).intact.upper
  have hin := panel_inside (hS i) hM
  have hD : points ((S i).panel (v i)) = frame (S i).o (v i) := lifted_points hin
  have hb := Margin.bulk_pos hν (v i)
  set b := Margin.bulk ν (v i)
  have hm₁ : mag (S i).graph 1 ((S i).panel (v i)) ≤ c*b := Margin.mag_upper hν hin le_rfl
  have hmq : mag (S i).graph (S i).q ((S i).panel (v i)) ≤ c*b := Margin.mag_upper hν hin hQ
  have hh := state_harm hν (hS i) hε.le h₁
  have hh₀ := harm_nonneg (S i).graph hq hQ (duration_pos hν p (v i)) ((S i).panel (v i)) ((S i).panel (v i))
  have hT := (ha (hS i).intact.origin hq hQ (hpr i) hD (Finset.Subset.refl _)).trans
    (mul_le_mul_of_nonneg_left hmq hA.le)
  have hs := h₂ (S i) (hwd i) _ hD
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
  rw [Margin.total_fine hν hq hQ a]
  refine ENNReal.ofReal_le_ofReal (hl.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ hrow
  rw [hTt]
  have k₁ := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ (3+t)*2 by positivity)
  have k₂ := mul_le_mul_of_nonneg_right hε₂ hb.le
  have k₃ := mul_le_mul_of_nonneg_right hε₁ hb.le
  linarith only [hh,k₁,k₂,k₃]

theorem panel_loss (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    {r : Demand} (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in atTop, ∀ S : Arrival, S.Wide r v →
      ∀ D : Finset ↥S.box, points D = frame S.o v →
        Chain.Projection.shortage S.graph (flat D) 1 ≤ ε * Margin.bulk ν v ^ 2)
    (hv : Tendsto v 𝒰 atTop) (hS : ∀ i, (S i).Ready M (v i)) (hwd : ∀ i, (S i).Wide r (v i))
    (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in 𝒰, ∀ a : ↥(S i).box, (∑ b ∈ (S i).panel (v i), Marked.total (S i).graph (S i).q a b
      (Margin.fine ν p (S i).box (S i).o (v i))) ≤ ENNReal.ofReal (δ * Margin.bulk ν (v i) *
        ∑ b ∈ (S i).panel (v i), response (S i).graph (S i).q a b) :=
  panel_loss_on hν hp hp' hM (fun ε hε => hv.eventually (hr ε hε)) hS hwd hpr he hδ

/-- The loss of the local readings vanishes after a bridge between two local windows. -/
theorem spot_lost_on (hν : IsFreeBoundaryState betaChi ν) (hj : Harmonic.Limit.Joint ν η atTop v)
    (hη : 0 ≤ η) (hu : 𝒰 ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16) (hC : 0 ≤ C)
    {r : Demand} (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, ∀ S : Arrival, S.Wide r (v i) →
      ∀ D : Finset ↥S.box, points D = frame S.o (v i) →
        Chain.Projection.shortage S.graph (flat D) 1 ≤ ε * Margin.bulk ν (v i) ^ 2)
    (hS : ∀ i, (S i).Ready M (v i)) (hwd : ∀ i, (S i).Wide r (v i))
    (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i)))
    (hw : ∀ᶠ i in 𝒰, width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε) (hψ : Window ψ ρ) (hκ : Window κ ρ)
    {f h : Space → ℝ} (hf : Window f ρ) (hh : Window h ρ) :
    Tendsto (fun i => final (S i).graph
      ((media hν v S (fun i => (hS i).intact.nonneg) i).spot ψ) []
        ((media hν v S (fun i => (hS i).intact.nonneg) i).raw κ)
          ((media hν v S (fun i => (hS i).intact.nonneg) i).lost ρ f h) (S i).q) 𝒰 (𝓝 0) := by
  obtain ⟨A,hA,ha⟩ := lost_damage (M := M) (p := p) hν hρ hC hf hh
  obtain ⟨B,hB,hb⟩ := Window.bounded hκ
  have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left hu
  set m := Harmonic.Volume.mass ν atTop v 1
  obtain ⟨K,hK,hk⟩ := spot_bounded (p := p) (l := []) hν hp hp' hM hρ hC Windows.nil hψ (m+1)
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
  filter_upwards [hw,hm,panel_loss_on hν hp hp' hM hr hS hwd hpr he hθ₀] with i h₁ h₂ h₃
  have hq := (hS i).intact.nonneg
  have hU : 0 < axial ν (2^(v i)) := axial_pos hν _
  have hV : (0:ℝ) < ((2:ℝ)^(v i))^3 := by positivity
  have hX := boxSum_pos hν (2^(v i))
  have hfm : Measurable (Margin.fine ν p (S i).box (S i).o (v i)) := Margin.measurable_fine
  set σ := (media hν v S (fun i => (hS i).intact.nonneg) i).spot ψ
  let a₀ := A / ((((2:ℝ)^(v i))^3)^2 * axial ν (2^(v i)))
  have ha₀ : 0 ≤ a₀ := by positivity
  have hunit : a₀ * (θ.toReal * Margin.bulk ν (v i)) ≤ A*(m+1) * θ.toReal := by
    have hb' : Margin.bulk ν (v i) = ((2:ℝ)^(v i))^3 * boxSum ν (2^(v i)) := by
      rw [Margin.bulk]; push_cast; rfl
    have : a₀ * (θ.toReal * Margin.bulk ν (v i)) =
        A * θ.toReal * (boxSum ν (2^(v i)) / (((2:ℝ)^(v i))^3 * axial ν (2^(v i)))) := by
      rw [hb']; simp only [a₀]; field_simp
    rw [this]
    have h₄ := (div_le_iff₀ (mul_pos hV hU)).mpr h₂
    have := mul_le_mul_of_nonneg_left h₄ (mul_nonneg hA hθ₀.le)
    linarith only [this]
  have hload : (∑ a, σ a * ENNReal.ofReal (∑ b ∈ (S i).panel (v i), response (S i).graph (S i).q a b)) ≤ K := by
    refine le_trans (le_of_eq ?_) (hk (S i) (v i) (hS i) (hpr i) h₁ h₂)
    rw [List.map_nil,← final_one _ hq,panel_law _ measurable_const]
    refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => response_nonneg ..]
    exact Finset.sum_congr rfl fun b _ => (Marked.total_one _ hq _ _).symm
  calc _ ≤ ENNReal.ofReal B * final (S i).graph σ [] (Chain.Adaptive.onPanel (S i) (v i))
        ((media hν v S (fun i => (hS i).intact.nonneg) i).lost ρ f h) (S i).q :=
        final_under (S i).graph (Medium.measurable_lost _ f h) (raw_panel hρ hκ hb)
    _ ≤ ENNReal.ofReal B * final (S i).graph σ [] (Chain.Adaptive.onPanel (S i) (v i))
        (fun r => ENNReal.ofReal a₀ * Margin.fine ν p (S i).box (S i).o (v i) r) (S i).q :=
        mul_le_mul_right (final_mono _ hq fun r h₀ h₁' => ha (S i) (v i) (hS i) h₁ r h₀ h₁') _
    _ = ENNReal.ofReal B * (ENNReal.ofReal a₀ * ∑ a, σ a * ∑ b ∈ (S i).panel (v i),
          Marked.total (S i).graph (S i).q a b (Margin.fine ν p (S i).box (S i).o (v i))) := by
        rw [final_scale _ hfm,panel_law _ hfm]
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal a₀ * ∑ a, σ a * ENNReal.ofReal (θ.toReal *
          Margin.bulk ν (v i) * ∑ b ∈ (S i).panel (v i), response (S i).graph (S i).q a b)) := by
        gcongr with a _
        exact h₃ a
    _ = ENNReal.ofReal B * (ENNReal.ofReal (a₀ * (θ.toReal * Margin.bulk ν (v i))) *
          ∑ a, σ a * ENNReal.ofReal (∑ b ∈ (S i).panel (v i), response (S i).graph (S i).q a b)) := by
        have hn : 0 ≤ θ.toReal * Margin.bulk ν (v i) := mul_nonneg hθ₀.le (Margin.bulk_pos hν _).le
        rw [ENNReal.ofReal_mul ha₀,mul_assoc (ENNReal.ofReal a₀),Finset.mul_sum
          (a := ENNReal.ofReal (θ.toReal * Margin.bulk ν (v i)))]
        refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun a _ => ?_))
        rw [ENNReal.ofReal_mul hn,mul_left_comm]
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (A*(m+1) * θ.toReal) * K) :=
        mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal hunit) hload) _
    _ = ENNReal.ofReal (B*(A*(m+1))) * K * θ := by
        rw [ENNReal.ofReal_mul' hθ₀.le,ENNReal.ofReal_toReal hθ,ENNReal.ofReal_mul hB.le]
        ring
    _ ≤ D * (ε/D) := mul_le_mul' le_self_add (min_le_right _ _)
    _ ≤ ε := ENNReal.mul_div_le

theorem spot_lost (hν : IsFreeBoundaryState betaChi ν) (hj : Harmonic.Limit.Joint ν η atTop v)
    (hη : 0 ≤ η) (hu : 𝒰 ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16) (hC : 0 ≤ C)
    {r : Demand} (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in atTop, ∀ S : Arrival, S.Wide r v →
      ∀ D : Finset ↥S.box, points D = frame S.o v →
        Chain.Projection.shortage S.graph (flat D) 1 ≤ ε * Margin.bulk ν v ^ 2)
    (hS : ∀ i, (S i).Ready M (v i)) (hwd : ∀ i, (S i).Wide r (v i))
    (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i)))
    (hw : ∀ᶠ i in 𝒰, width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε) (hψ : Window ψ ρ) (hκ : Window κ ρ)
    {f h : Space → ℝ} (hf : Window f ρ) (hh : Window h ρ) :
    Tendsto (fun i => final (S i).graph
      ((media hν v S (fun i => (hS i).intact.nonneg) i).spot ψ) []
        ((media hν v S (fun i => (hS i).intact.nonneg) i).raw κ)
          ((media hν v S (fun i => (hS i).intact.nonneg) i).lost ρ f h) (S i).q) 𝒰 (𝓝 0) :=
  spot_lost_on hν hj hη hu hp hp' hM hρ hC (fun ε hε => hu (hj.grows.eventually (hr ε hε)))
    hS hwd hpr hw he hψ hκ hf hh

/-- Two local windows are quiet at arrival states in sufficiently large boxes. -/
theorem quiet_local_on (hν : IsFreeBoundaryState betaChi ν) (hj : Harmonic.Limit.Joint ν η atTop v)
    (hη : 0 ≤ η) (hu : 𝒰 ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16) (hC : 0 ≤ C)
    {r : Demand} (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, ∀ S : Arrival, S.Wide r (v i) →
      ∀ D : Finset ↥S.box, points D = frame S.o (v i) →
        Chain.Projection.shortage S.graph (flat D) 1 ≤ ε * Margin.bulk ν (v i) ^ 2)
    (hS : ∀ i, (S i).Ready M (v i)) (hwd : ∀ i, (S i).Wide r (v i))
    (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i)))
    (hw : ∀ᶠ i in 𝒰, width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε) (hψ : Window ψ ρ) (hκ : Window κ ρ) :
    Quiet 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ
      (fun i => (media hν v S (fun i => (hS i).intact.nonneg) i).spot ψ)
      fun i => (media hν v S (fun i => (hS i).intact.nonneg) i).raw κ :=
  quiet_middle hν hj hη hu hp hp' hM hρ hC hS hpr hw hψ hκ fun _ _ hf hh =>
    spot_lost_on hν hj hη hu hp hp' hM hρ hC hr hS hwd hpr hw he hψ hκ hf hh

theorem quiet_local (hν : IsFreeBoundaryState betaChi ν) (hj : Harmonic.Limit.Joint ν η atTop v)
    (hη : 0 ≤ η) (hu : 𝒰 ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16) (hC : 0 ≤ C)
    {r : Demand} (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in atTop, ∀ S : Arrival, S.Wide r v →
      ∀ D : Finset ↥S.box, points D = frame S.o v →
        Chain.Projection.shortage S.graph (flat D) 1 ≤ ε * Margin.bulk ν v ^ 2)
    (hS : ∀ i, (S i).Ready M (v i)) (hwd : ∀ i, (S i).Wide r (v i))
    (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i)))
    (hw : ∀ᶠ i in 𝒰, width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε) (hψ : Window ψ ρ) (hκ : Window κ ρ) :
    Quiet 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ
      (fun i => (media hν v S (fun i => (hS i).intact.nonneg) i).spot ψ)
      fun i => (media hν v S (fun i => (hS i).intact.nonneg) i).raw κ :=
  quiet_local_on hν hj hη hu hp hp' hM hρ hC (fun ε hε => hu (hj.grows.eventually (hr ε hε)))
    hS hwd hpr hw he hψ hκ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
