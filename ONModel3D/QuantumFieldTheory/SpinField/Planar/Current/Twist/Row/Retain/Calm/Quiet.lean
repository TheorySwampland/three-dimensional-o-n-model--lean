module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.After
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Source

/-!
# Local readings of graph arrivals with bounded inflow

The same second-moment estimate suffices for arbitrary starting
weights. Their normalized inflow also bounds every fixed word of
local marks. Tests at the active vertex and tests ending at a
second local window are obtained by specialization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain Threshold
open Height.Wave (Space)
open Long.Cone.State (Window)
open Relative (duration_pos)
open NearLeg (width)
open Long.Cone.Order (Medium Windows load load_scale)
open Long.Cone.Calm (Chosen Quiet)
open Arrival
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {κ : Space → ℝ}
    {ρ p C η : ℝ} {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Filter ℕ}

theorem second (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) (hv : Tendsto v 𝒰 atTop) (hS : ∀ i, (S i).Ready M (v i))
    (hi : ∀ i, Local.Interior ν (S i) (v i) (Local.allowance hν hp hp' (v i))) :
    Second ν p v S 𝒰 := by
  have ha := Margin.powers hν hp hp' 5 2
  refine ⟨ha.choose,ha.choose_spec.1,?_⟩
  filter_upwards [hv.eventually (eventually_ge_atTop 2)] with i hii
  have h := hS i
  have hδ := Local.allowance_pos hν hp hp' (v i)
  have hkδ := (Local.exists_allowance hν hp hp' (v i)).choose_spec.2.2 2 hii
  exact total_cost (S i).graph h.nonneg (duration_pos hν p (v i)) (h.clean hM)
    ((S i).panel (v i)) 2 ha.choose_spec.1.le ((ha.choose_spec.2 (v i)).choose_spec.2
      (S i).graph (S i).loc (S i).P (o := Relative.Probe.base (S i).o (v i)) h.nonneg h.upper
      (fun x hx => h.right x (panel_subset hM hx)) (fun x hx => h.clock x (panel_subset hM hx))
      ((hi i).mono hδ hkδ) (h.panel_eq hM) (Finset.Subset.refl _) (Finset.Subset.refl _))

variable (hν : IsFreeBoundaryState betaChi ν) (hj : Harmonic.Limit.Joint ν η atTop v)
    (hη : 0 ≤ η) (hu : 𝒰 ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hC : 0 ≤ C) (hS : ∀ i, (S i).Ready M (v i))
    (hi : ∀ i, Local.Interior ν (S i) (v i) (Local.allowance hν hp hp' (v i)))
    (hg : ∀ i, (S i).Bounds ν (v i))
    (hw : ∀ᶠ i in 𝒰, width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i)))
    (hr : Shortage ν v S 𝒰)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε)

include hν hj hη hu hp hp' hM hρ hC hS hi hw

theorem spot_inflow (hκ : Window κ ρ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ i in 𝒰,
    inflow (S i) (v i) ((medium hν (v i) (S i) (hS i).nonneg).spot κ) ≤ K := by
  let D := Harmonic.Volume.mass ν atTop v 1
  obtain ⟨K,hK,hk⟩ := Local.spot_bounded hν hp hp' hM hρ hC Windows.nil hκ (D+1)
  refine ⟨K,hK,?_⟩
  have hm := (Harmonic.Volume.unit_mass hj hη).mono_left hu
  filter_upwards [hw,hm.eventually (gt_mem_nhds (lt_add_one D))] with i h₁ h₂
  rw [inflow_load _ _ _ (hS i).nonneg]
  exact hk (S i) (v i) (hS i) (hi i) (Nat.zero_le _) h₁
    ((div_lt_iff₀ (mul_pos (by positivity) (axial_pos hν _))).mp h₂).le

include hg hr he

theorem quiet {σ : ∀ i, (S i).I → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hσ : ∀ᶠ i in 𝒰, inflow (S i) (v i) (σ i) ≤ K) (hκ : Window κ ρ) :
    Quiet 𝒰 (media hν v S fun i => (hS i).nonneg) ρ σ
      fun i => (media hν v S (fun i => (hS i).nonneg) i).raw κ where
  bounded l hl := by
    obtain ⟨B,hB,hb⟩ := Long.Cone.Order.Window.bounded hκ
    obtain ⟨L,hL,hl'⟩ := Local.load_row hν hp hp' hM hρ hC hl
    refine ⟨ENNReal.ofReal B * (ENNReal.ofReal L * K), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK),?_⟩
    filter_upwards [hσ,hw,hu (hj.grows.eventually (eventually_ge_atTop l.length))]
      with i h₁ h₂ h₃
    refine (load_scale (S i).graph (hS i).nonneg (raw_panel hρ hκ hb)).trans ?_
    refine mul_le_mul_right ((hl' _ _ (hS i) (hi i) h₃ h₂ (σ i)).trans ?_) _
    rw [inflow_scale _ _ _ hL]
    exact mul_le_mul_right h₁ _
  count := ⟨32^3,.of_forall fun i => Local.count_box hν (hS i) hM hρ⟩
  upper f h hf hh := by
    have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left hu
    obtain ⟨K,hK⟩ := state_upper hν hp hp' hM hρ hC hf hh (Harmonic.Volume.mass ν atTop v 1 + 1)
    refine ⟨K,?_⟩
    filter_upwards [hw,hmass.eventually (gt_mem_nhds (lt_add_one _))] with i h₁ h₂
    exact hK (S i) (v i) (hS i) (hg i) h₁
      ((div_lt_iff₀ (mul_pos (by positivity) (axial_pos hν _))).mp h₂).le
  loss _ _ hf hh := lost_on hν hj hη hu hM hρ hC hS hg hr
    (second hν hp hp' hM (hj.grows.mono_left hu) hS hi) hw he hκ hK hσ hf hh

theorem ways_of_chosen
    (hl : ∀ (σ : ∀ i, (S i).I → ℝ≥0∞) (K : ℝ≥0∞), K ≠ ⊤ →
      (∀ᶠ i in 𝒰, inflow (S i) (v i) (σ i) ≤ K) → ∀ f, Window f ρ →
      Chosen 𝒰 (media hν v S fun i => (hS i).nonneg) ρ σ
        fun i => (media hν v S (fun i => (hS i).nonneg) i).raw f)
    (hb : ∀ f, Window f ρ → Chosen 𝒰 (media hν v S fun i => (hS i).nonneg) ρ
      (fun i => (media hν v S (fun i => (hS i).nonneg) i).raw f)
      (source hν v S fun i => (hS i).nonneg)) :
    Local.Ways hν v S (fun i => (hS i).nonneg) 𝒰 ρ := by
  have ha : ∀ᶠ i in 𝒰, inflow (S i) (v i)
      (source hν v S (fun i => (hS i).nonneg) i) ≤ 1 :=
    .of_forall fun i => (active_inflow (hS i).row_pos).le
  refine ⟨fun κ f hκ hf => ?_,fun f hf => ?_,fun f hf => ?_⟩
  · obtain ⟨K,hK,hk⟩ := spot_inflow hν hj hη hu hp hp' hM hρ hC hS hi hw hκ
    exact (hl _ K hK hk f hf).calm (quiet hν hj hη hu hp hp' hM hρ hC hS hi hg hw hr he hK hk hf)
  · exact (hl _ 1 ENNReal.one_ne_top ha f hf).calm
      (quiet hν hj hη hu hp hp' hM hρ hC hS hi hg hw hr he ENNReal.one_ne_top ha hf)
  · exact (hb f hf).calm
      (quiet hν hj hη hu hp hp' hM hρ hC hS hi hg hw hr he ENNReal.one_ne_top ha hf).reverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
