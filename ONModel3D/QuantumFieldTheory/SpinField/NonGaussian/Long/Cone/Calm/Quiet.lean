module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Chosen
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Site

/-! The calm of the marked time at arrival states follows from the estimate for chosen sets. The loads and the local readings are bounded by the relative time estimates, and the loss after the complete bridge vanishes for the active vertex. For two local windows this loss is a separate input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Bridge.Chain Bridge.Chain.Marks
open Threshold
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (Pristine duration duration_pos)
open Relative.Probe (frame frame_outside frame_row lifted_points points_card)
open NearLeg (width)
open Critical (slidingConstant slidingConstant_pos)
open Bridge.Prediction (mem_observedSites region_mono)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {f h κ : Space → ℝ} {ρ p C D η : ℝ}

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ τ τ' : I → ℝ≥0∞} {q : I → ℝ} {X : Reading I} {B : ℝ≥0∞}

theorem final_under (hX : Measurable X) (h : ∀ y, τ' y ≤ B * τ y) :
    final g σ [] τ' X q ≤ B * final g σ [] τ X q := by
  rw [final_law g hX,final_law g hX,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm B,Finset.mul_sum (a := B)]
  exact mul_le_mul_right (Finset.sum_le_sum fun b _ =>
    (mul_le_mul_left (h b) _).trans_eq (mul_assoc ..)) _
end

theorem panel_inside {S : Arrival} {v : ℕ} (hS : S.Ready M v) (hM : 16 ≤ M) : frame S.o v ⊆ S.box :=
  (frame_outside S.o v).trans ((region_mono _ (Nat.mul_le_mul_right _ hM)).trans hS.intact.inside)

/-- The number of the sites in a ball inside the panel. -/
theorem state_count (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) (hρ : ρ < 16) {S : Arrival}
    {v : ℕ} (hS : S.Ready M v) :
    (((medium hν v S hS.intact.nonneg).within ρ).card:ℝ) ≤
      32^3 * (medium hν v S hS.intact.nonneg).volume := by
  have hs : ((medium hν v S hS.intact.nonneg).within ρ : Finset ↥S.box) ⊆ S.panel v := fun y hy =>
    place_panel hρ ((medium hν v S hS.intact.nonneg).mem_within.mp hy)
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans_eq ?_
  rw [← points_card,lifted_points (panel_inside hS hM)]
  exact Adaptive.frame_count S.o v

/-- The local readings of the initial radii are bounded at every site of the panel. -/
theorem state_upper (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hρ : ρ < 16) (hC : 0 ≤ C) (hf : Window f ρ) (hh : Window h ρ) (D : ℝ) :
    ∃ K : ℝ, ∀ (S : Arrival) (v : ℕ) (hS : S.Ready M v), width ν p v ≤ C * Qualification.amplitude ν (2^v) →
      boxSum ν (2^v) ≤ D * (((2:ℝ)^v)^3 * axial ν (2^v)) →
        ∀ y ∈ (medium hν v S hS.intact.nonneg).within ρ,
          (medium hν v S hS.intact.nonneg).one f S.q y + (medium hν v S hS.intact.nonneg).two f h S.q y ≤ K := by
  obtain ⟨F,hF,hfF⟩ := Window.bounded hf
  obtain ⟨H,hH,hhH⟩ := Window.bounded hh
  obtain ⟨A,hA,ha⟩ := Adaptive.site_bound hν hp hp'
  have hs := slidingConstant_pos
  refine ⟨F*(slidingConstant*32^2)*D + F*H*A*C*D,fun S v hS hw hb y hy => ?_⟩
  have hyP : y ∈ S.panel v := place_panel hρ ((medium hν v S hS.intact.nonneg).mem_within.mp hy)
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hU : 0 < axial ν (2^v) := axial_pos hν _
  have hT := Qualification.amplitude_pos hν (2^v)
  have hX := boxSum_pos hν (2^v)
  have hin {k : Space → ℝ} (hk : Window k ρ) (z : ↥S.box) (hz : z ∉ S.panel v) :
      k (place v S.o z.val) = 0 := hk.outside _ (not_le.mp fun h => hz (place_panel hρ h))
  have h₁ : near S.graph S.q y (fun b => f (place v S.o b.val)) ≤ F * (slidingConstant*32^2*boxSum ν (2^v)) := by
    rw [near,← Finset.sum_subset (Finset.subset_univ (S.panel v)) fun b _ hz => by rw [hin hf b hz,zero_mul]]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (frame_row hν hS.intact.upper ((mem_observedSites ..).mp hyP)) hF.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [response_comm S.graph S.q y b]
    exact mul_le_mul_of_nonneg_right (hfF _) (response_nonneg ..)
  have h₂ : cross S.graph S.q y (fun b => f (place v S.o b.val)) (fun b => h (place v S.o b.val)) ≤
      F * H * (A * duration ν p v * boxSum ν (2^v)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha hS.intact.origin hS.intact.nonneg hS.intact.upper y hyP)
      (mul_nonneg hF.le hH.le))
    rw [cross,Finset.sum_div,← Finset.sum_subset (Finset.subset_univ (S.panel v)) fun a _ hz => by
      simp only [hin hf a hz,zero_mul,Finset.sum_const_zero,zero_div],Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_div,← Finset.sum_subset (Finset.subset_univ (S.panel v)) fun b _ hz => by
      simp only [hin hh b hz,mul_zero,zero_mul,zero_div],Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hfF _) (hhH _) (hh.nonneg _) hF.le)
      (div_nonneg (pairResponse_nonneg _ hS.intact.nonneg ..) zero_le_two)
  refine add_le_add ?_ ?_
  · change near S.graph S.q y (fun b => f (place v S.o b.val)) / (((2:ℝ)^v)^3 * axial ν (2^v)) ≤ _
    rw [div_le_iff₀ (mul_pos hV hU)]
    have := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ F*(slidingConstant*32^2))
    linarith only [h₁,this]
  · change cross S.graph S.q y (fun b => f (place v S.o b.val)) (fun b => h (place v S.o b.val)) /
      ((((2:ℝ)^v)^3)^2 * axial ν (2^v) * Qualification.amplitude ν (2^v)) ≤ _
    rw [div_le_iff₀ (by positivity)]
    refine h₂.trans ?_
    rw [duration]
    have hw₀ := (NearLeg.width_pos hν p v).le
    calc F*H*(A*(((2:ℝ)^v)^3*width ν p v)*boxSum ν (2^v)) =
        F*H*A*((2:ℝ)^v)^3*(width ν p v*boxSum ν (2^v)) := by ring
      _ ≤ F*H*A*((2:ℝ)^v)^3*(C*Qualification.amplitude ν (2^v)*(D*(((2:ℝ)^v)^3*axial ν (2^v)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hw hb hX.le (by positivity)) (by positivity)
      _ = _ := by ring

variable {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Filter ℕ}

/-- The bounds common to all start and terminal weights at arrival states. -/
theorem quiet_of (hν : IsFreeBoundaryState betaChi ν) (hj : Harmonic.Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (hu : 𝒰 ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16) (hC : 0 ≤ C)
    (hS : ∀ i, (S i).Ready M (v i))
    (hw : ∀ᶠ i in 𝒰, width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i)))
    {σ τ : ∀ i, (media hν v S (fun i => (hS i).intact.nonneg) i).I → ℝ≥0∞}
    (hb : ∀ l, Windows l ρ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in 𝒰, load (S i).graph (σ i)
      (l.map (media hν v S (fun i => (hS i).intact.nonneg) i).mark : List (↥(S i).box → ℝ≥0∞)) (τ i) (S i).q ≤ C)
    (hl : ∀ f h, Window f ρ → Window h ρ → Tendsto (fun i => final (S i).graph (σ i) [] (τ i)
      ((media hν v S (fun i => (hS i).intact.nonneg) i).lost ρ f h) (S i).q) 𝒰 (𝓝 0)) :
    Quiet 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ σ τ where
  bounded := hb
  count := ⟨32^3,.of_forall fun i => state_count hν hM hρ (hS i)⟩
  upper f h hf hh := by
    have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left hu
    obtain ⟨K,hK⟩ := state_upper hν hp hp' hρ hC hf hh (Harmonic.Volume.mass ν atTop v 1 + 1)
    refine ⟨K,?_⟩
    filter_upwards [hw,hmass.eventually (gt_mem_nhds (lt_add_one _))] with i h₁ h₂
    exact hK (S i) (v i) (hS i) h₁ ((div_lt_iff₀ (mul_pos (by positivity) (axial_pos hν _))).mp h₂).le
  loss := hl

variable [𝒰.NeBot]

/-- The active vertex as start and a local window as end. -/
theorem quiet_ahead (hν : IsFreeBoundaryState betaChi ν) (hj : Harmonic.Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (hu : 𝒰 ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16) (hC : 0 ≤ C)
    (hS : ∀ i, (S i).Ready M (v i)) (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i)))
    (hw : ∀ᶠ i in 𝒰, width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε) (hκ : Window κ ρ) :
    Quiet 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ (source hν v S fun i => (hS i).intact.nonneg)
      fun i => (media hν v S (fun i => (hS i).intact.nonneg) i).raw κ := by
  obtain ⟨B,hB,hb⟩ := Window.bounded hκ
  refine quiet_of hν hj hη hu hp hp' hM hρ hC hS hw (fun l hl => ?_) fun f h hf hh => ?_
  · obtain ⟨K,hK,hk⟩ := source_bounded (p := p) hν hp hp' hM hρ hC hl
    refine ⟨ENNReal.ofReal B * K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,?_⟩
    filter_upwards [hw] with i h₁
    exact (load_scale (S i).graph (hS i).intact.nonneg (raw_panel hρ hκ hb)).trans
      (mul_le_mul_right (hk (S i) (v i) (hS i) (hpr i) h₁) _)
  · have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B)
      (source_lost hν hj hη hu hρ hC hS hw he hf hh) (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) fun i => ?_
    exact final_under (S i).graph (Medium.measurable_lost _ f h) (raw_panel hρ hκ hb)

/-- A quiet pair of weights is quiet in the other direction. -/
theorem Quiet.reverse {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {ρ : ℝ} {σ τ : ∀ i, (M i).I → ℝ≥0∞}
    (h : Quiet 𝒰 M ρ σ τ) : Quiet 𝒰 M ρ τ σ where
  bounded l hl := by
    obtain ⟨C,hC,hc⟩ := h.bounded l.reverse hl.reverse
    refine ⟨C,hC,hc.mono fun i hi => ?_⟩
    rw [load_reverse _ (M i).nonneg,← List.map_reverse]
    exact hi
  count := h.count
  upper := h.upper
  loss f k hf hk := (h.loss f k hf hk).congr fun i => by
    rw [final_reverse _ ((M i).measurable_lost f k),List.reverse_nil]

omit [𝒰.NeBot] in
/-- Two local windows, with the loss of the local readings after a local bridge as an input. -/
theorem quiet_middle (hν : IsFreeBoundaryState betaChi ν) (hj : Harmonic.Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (hu : 𝒰 ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16) (hC : 0 ≤ C)
    (hS : ∀ i, (S i).Ready M (v i)) (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i)))
    (hw : ∀ᶠ i in 𝒰, width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i)))
    {ψ : Space → ℝ} (hψ : Window ψ ρ) (hκ : Window κ ρ)
    (hl : ∀ f h, Window f ρ → Window h ρ → Tendsto (fun i => final (S i).graph
      ((media hν v S (fun i => (hS i).intact.nonneg) i).spot ψ) []
        ((media hν v S (fun i => (hS i).intact.nonneg) i).raw κ)
          ((media hν v S (fun i => (hS i).intact.nonneg) i).lost ρ f h) (S i).q) 𝒰 (𝓝 0)) :
    Quiet 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ
      (fun i => (media hν v S (fun i => (hS i).intact.nonneg) i).spot ψ)
      fun i => (media hν v S (fun i => (hS i).intact.nonneg) i).raw κ := by
  obtain ⟨B,hB,hb⟩ := Window.bounded hκ
  have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left hu
  refine quiet_of hν hj hη hu hp hp' hM hρ hC hS hw (fun l hl => ?_) hl
  obtain ⟨K,hK,hk⟩ := spot_bounded (p := p) hν hp hp' hM hρ hC hl hψ (Harmonic.Volume.mass ν atTop v 1 + 1)
  refine ⟨ENNReal.ofReal B * K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,?_⟩
  filter_upwards [hw,hmass.eventually (gt_mem_nhds (lt_add_one _))] with i h₁ h₂
  exact (load_scale (S i).graph (hS i).intact.nonneg (raw_panel hρ hκ hb)).trans (mul_le_mul_right
    (hk (S i) (v i) (hS i) (hpr i) h₁ ((div_lt_iff₀ (mul_pos (by positivity) (axial_pos hν _))).mp h₂).le) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end