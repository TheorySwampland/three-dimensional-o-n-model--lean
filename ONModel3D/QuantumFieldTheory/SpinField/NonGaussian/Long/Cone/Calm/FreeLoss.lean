module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Near
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Ahead

/-! The calm of the marked time between two local windows with full radii, at any scale with bounded units. The damage of full radii is zero, so only the shortage of the panel enters the loss of the local readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Bridge.Chain Bridge.Chain.Adaptive
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (Pristine duration duration_pos points)
open Relative.Probe (frame lifted_points)
open NearLeg (width)
open Qualification (amplitude amplitude_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial axial_pos boxDensity)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {κ ψ f h : Space → ℝ} {ρ p A : ℝ} {v : ℕ}

/-- The units of a record at its own scale. -/
theorem record_units (hr : Record ν p A v) : width ν p v ≤ A * amplitude ν (2^v) ∧
    boxSum ν (2^v) ≤ A * (((2:ℝ)^v)^3 * axial ν (2^v)) := by
  constructor
  · have := hr.width v 0 rfl
    rwa [pow_zero,Real.one_rpow,mul_one] at this
  · have := hr.density v 0 rfl
    rw [pow_zero,one_pow,mul_one,boxDensity,div_le_iff₀ (by positivity)] at this
    push_cast at this
    linarith only [this]

theorem harm_one {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E) (D Y : Finset I) (m : ℝ) :
    harm g D Y m 1 = 0 := by
  simp [harm,damage]

/-- The mean damage after one bridge, for full radii and a small shortage of the panel. -/
theorem full_loss (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : Arrival) (v : ℕ), S.Ready M v → S.q = 1 → Pristine ν S.q (S.panel v) →
      (∀ D : Finset ↥S.box, points D = frame S.o v →
        Chain.Projection.shortage S.graph (flat D) 1 ≤ ε * Margin.bulk ν v ^ 2) →
      ∀ a : ↥S.box, (∑ b ∈ S.panel v, Marked.total S.graph S.q a b (Margin.fine ν p S.box S.o v)) ≤
        ENNReal.ofReal (δ * Margin.bulk ν v * ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  obtain ⟨A,hA,ha⟩ := window_moment hν hp hp' 5 2
  have hc := Margin.ceiling_pos
  set c := Margin.ceiling
  let t := 2*A*c/δ
  have ht : 0 < t := by positivity
  obtain ⟨ε,hε,hε₂⟩ : ∃ ε : ℝ, 0 < ε ∧ (3+t)*(2*Real.sqrt ε) ≤ δ/2 := by
    have hl : Tendsto (fun ε : ℝ => (3+t)*(2*Real.sqrt ε)) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun ε : ℝ => (3+t)*(2*Real.sqrt ε) := by fun_prop
      have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using this
    obtain ⟨ε,h₁,h₃⟩ := ((hl.eventually (gt_mem_nhds (show 0 < δ/2 by positivity))).and self_mem_nhdsWithin).exists
    exact ⟨ε,h₃,h₁.le⟩
  refine ⟨ε,hε,fun S v hS h1 hpr hs a => ?_⟩
  have hq := hS.intact.nonneg
  have hQ := hS.intact.upper
  have hin := panel_inside hS hM
  have hD : points (S.panel v) = frame S.o v := lifted_points hin
  have hb := Margin.bulk_pos hν v
  set b := Margin.bulk ν v
  have hT := (ha hS.intact.origin hq hQ hpr hD (Finset.Subset.refl _)).trans
    (mul_le_mul_of_nonneg_left (Margin.mag_upper hν hin hQ) hA.le)
  have hrow := row_nonneg S.graph S.q a (S.panel v)
  have hl := harm_after S.graph hq hQ (duration_pos hν p v) ht (S.panel v) hT a
  have hz : harm S.graph (S.panel v) (S.panel v) (duration ν p v) S.q = 0 := by rw [h1]; exact harm_one ..
  rw [hz,mul_zero,add_zero,zero_add] at hl
  have hsqrt : Real.sqrt (Chain.Projection.shortage S.graph (flat (S.panel v)) 1) ≤ Real.sqrt ε * b := by
    rw [← Real.sqrt_sq hb.le,← Real.sqrt_mul hε.le]
    exact Real.sqrt_le_sqrt (hs _ hD)
  have hTt : A*(c*b)/t = δ/2*b := by
    simp only [t]
    field_simp
  rw [Margin.total_fine hν hq hQ a]
  refine ENNReal.ofReal_le_ofReal (hl.trans (mul_le_mul_of_nonneg_right ?_ hrow))
  change (3+t)*(2*Real.sqrt _) + A*(c*b)/t ≤ δ*b
  rw [hTt]
  have k₁ := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ (3+t)*2 by positivity)
  have k₂ := mul_le_mul_of_nonneg_right hε₂ hb.le
  linarith only [k₁,k₂]

/-- The loss of the local readings between two local windows is paid by the mean damage. -/
theorem local_loss (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M) (hρ : ρ < 16) (hA : 0 ≤ A)
    (hψ : Window ψ ρ) (hκ : Window κ ρ) (hf : Window f ρ) (hh : Window h ρ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Arrival) (v : ℕ) (hS : S.Ready M v), Pristine ν S.q (S.panel v) → Record ν p A v →
      ∀ θ : ℝ, 0 ≤ θ → (∀ a : ↥S.box, (∑ b ∈ S.panel v, Marked.total S.graph S.q a b (Margin.fine ν p S.box S.o v)) ≤
        ENNReal.ofReal (θ * Margin.bulk ν v * ∑ b ∈ S.panel v, response S.graph S.q a b)) →
      final S.graph ((medium hν v S hS.intact.nonneg).spot ψ) [] ((medium hν v S hS.intact.nonneg).raw κ)
        ((medium hν v S hS.intact.nonneg).lost ρ f h) S.q ≤ K * ENNReal.ofReal θ := by
  obtain ⟨A₁,hA₁,ha⟩ := lost_damage (M := M) (p := p) hν hρ hA hf hh
  obtain ⟨B,hB,hb⟩ := Window.bounded hκ
  obtain ⟨K,hK,hk⟩ := spot_bounded (p := p) (l := []) hν hp hp' hM hρ hA Windows.nil hψ A
  refine ⟨ENNReal.ofReal (B*(A₁*A))*K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,fun S v hS hpr hr θ hθ h₃ => ?_⟩
  have hq := hS.intact.nonneg
  have hU : 0 < axial ν (2^v) := axial_pos hν _
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  obtain ⟨h₁,h₂⟩ := record_units hr
  have hfm : Measurable (Margin.fine ν p S.box S.o v) := Margin.measurable_fine
  set σ := (medium hν v S hq).spot ψ
  let a₀ := A₁ / ((((2:ℝ)^v)^3)^2 * axial ν (2^v))
  have ha₀ : 0 ≤ a₀ := by positivity
  have hunit : a₀ * (θ * Margin.bulk ν v) ≤ A₁*A*θ := by
    have hb' : Margin.bulk ν v = ((2:ℝ)^v)^3 * boxSum ν (2^v) := by
      rw [Margin.bulk]; push_cast; rfl
    have : a₀ * (θ * Margin.bulk ν v) = A₁ * θ * (boxSum ν (2^v) / (((2:ℝ)^v)^3 * axial ν (2^v))) := by
      rw [hb']; simp only [a₀]; field_simp
    rw [this]
    have h₄ := (div_le_iff₀ (mul_pos hV hU)).mpr h₂
    have := mul_le_mul_of_nonneg_left h₄ (mul_nonneg hA₁ hθ)
    linarith only [this]
  have hload : (∑ a, σ a * ENNReal.ofReal (∑ b ∈ S.panel v, response S.graph S.q a b)) ≤ K := by
    refine le_trans (le_of_eq ?_) (hk S v hS hpr h₁ h₂)
    exact inflow_load S v σ
  have hn : 0 ≤ θ * Margin.bulk ν v := mul_nonneg hθ (Margin.bulk_pos hν _).le
  calc _ ≤ ENNReal.ofReal B * final S.graph σ [] (Chain.Adaptive.onPanel S v)
        ((medium hν v S hq).lost ρ f h) S.q :=
        final_under S.graph (Medium.measurable_lost _ f h) (raw_panel hρ hκ hb)
    _ ≤ ENNReal.ofReal B * final S.graph σ [] (Chain.Adaptive.onPanel S v)
        (fun r => ENNReal.ofReal a₀ * Margin.fine ν p S.box S.o v r) S.q :=
        mul_le_mul_right (final_mono _ hq fun r h₀ h₁' => ha S v hS h₁ r h₀ h₁') _
    _ = ENNReal.ofReal B * (ENNReal.ofReal a₀ * ∑ a, σ a * ∑ b ∈ S.panel v,
          Marked.total S.graph S.q a b (Margin.fine ν p S.box S.o v)) := by
        rw [final_scale _ hfm,panel_law _ hfm]
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal a₀ * ∑ a, σ a * ENNReal.ofReal (θ *
          Margin.bulk ν v * ∑ b ∈ S.panel v, response S.graph S.q a b)) := by
        gcongr with a _
        exact h₃ a
    _ = ENNReal.ofReal B * (ENNReal.ofReal (a₀ * (θ * Margin.bulk ν v)) *
          ∑ a, σ a * ENNReal.ofReal (∑ b ∈ S.panel v, response S.graph S.q a b)) := by
        rw [ENNReal.ofReal_mul ha₀,mul_assoc (ENNReal.ofReal a₀),Finset.mul_sum
          (a := ENNReal.ofReal (θ * Margin.bulk ν v))]
        refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun a _ => ?_))
        rw [ENNReal.ofReal_mul hn,mul_left_comm]
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (A₁*A*θ) * K) :=
        mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal hunit) hload) _
    _ = _ := by
        rw [ENNReal.ofReal_mul' hθ,ENNReal.ofReal_mul hB.le]
        ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
