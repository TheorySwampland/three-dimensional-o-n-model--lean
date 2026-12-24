module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Settle

/-! A local terminal weight. Its separated tuples have the price one, and all readings of the whole
path are bounded by the inflow of the start. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open Height.Wave (Space)
open State (Window Arrival place)
open Qualification (amplitude amplitude_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

theorem settle (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) {l : List (Space → ℝ)} {φ : Space → ℝ} (hl : Windows l ρ)
    (hφ : Window φ ρ) {B₀ ε : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 < ε) : ∃ (C : ℝ) (v₀ : ℕ), 0 ≤ C ∧
      ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v), v₀ ≤ v → ∀ σ τ : ↥S.box → ℝ≥0∞,
        (∀ y, τ y ≤ ENNReal.ofReal B₀ * Adaptive.onPanel S v y) →
        ∀ B : (↥S.box → ℝ) → Set ↥S.box, Seen B → (∀ r, ∀ x ∈ B r, x ∈ ball S v ρ) →
        part S.graph σ (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
          ((medium hν v S h.ready.intact.nonneg).mark φ) τ B S.q ≤
          ENNReal.ofReal ε * inflow S v σ + ENNReal.ofReal C * mass S.graph σ
            (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
              (fun u r => (medium hν v S h.ready.intact.nonneg).size (B r) * leg S.graph τ u r) S.q := by
  obtain ⟨β,hβ,hcell⟩ := tide_cell (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨γ,hγ,hγ',hshed⟩ := shed_mean (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨T,m,α,κ,ht⟩ := exists_tuned hβ hγ hγ'
  obtain ⟨D,C,hD,hC,hT⟩ := priced_local hν hp hp' (m+2) ht.odd
  obtain ⟨D',C',hD',hC',hT'⟩ := paired_local hν (m+2) ht.odd
  obtain ⟨K₁,hK₁,hk₁⟩ := tide_leg (p := p) (A := A) hν hp hp' hM hρ hA hl
  obtain ⟨K₂,hK₂,hk₂⟩ := hcell l hl m
  obtain ⟨K₃,hK₃,hk₃⟩ := hshed l hl
  obtain ⟨K₄,hK₄,hk₄⟩ := tide_lag (p := p) (A := A) hν hp hp' hM hρ hA hl hφ
  let K := 32^3+K₁+K₂+K₃+K₄
  obtain ⟨C₁,v₀,hC₁,hc⟩ := settle_end (p := p) (A := A) (M := M) hν hp hp' hM hρ hA hγ hγ' ht hD hC hD' hC' 0
    hl hφ (B₀ := B₀*K) (by positivity) hε
  refine ⟨C₁,v₀,hC₁,fun S v h hv σ τ hτ B hB hball => hc S v h hv σ τ _ Set.univ ?_ B hB hball
    fun _ _ _ => Set.mem_univ _⟩
  have hq := h.ready.intact.nonneg
  have hN : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hb := amplitude_pos hν (2^v)
  have hlm := measurable_lag ((medium hν v S hq).mark φ) S.q
  have hend {x : ℝ≥0∞} {a a' : ℝ} (ha : a ≤ a'*K) (hx : x ≤ ENNReal.ofReal B₀ *
      (ENNReal.ofReal a * inflow S v σ)) : x ≤ ENNReal.ofReal (B₀*(a'*K)) * inflow S v σ := by
    rw [← mul_assoc,← ENNReal.ofReal_mul hB₀] at hx
    exact hx.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hB₀)) le_rfl)
  have hsum (t : ℕ) : (∑ b, τ b * ENNReal.ofReal ((fun _ : ↥S.box => (1:ℝ)) b)) * inflow S v σ ≤
      ENNReal.ofReal (B₀*K * (((2:ℝ)^t)^12 * ((2:ℝ)^v)^3)) * inflow S v σ := by
    have hX : (1:ℝ) ≤ ((2:ℝ)^t)^12 := one_le_pow₀ (one_le_pow₀ one_le_two)
    simp only [ENNReal.ofReal_one,mul_one]
    refine mul_le_mul' ?_ le_rfl
    calc ∑ b, τ b ≤ ENNReal.ofReal B₀ * ENNReal.ofReal (32^3*((2:ℝ)^v)^3) := by
          rw [← panel_total h.ready hM,Finset.mul_sum]
          exact Finset.sum_le_sum fun y _ => hτ y
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hB₀]
        refine ENNReal.ofReal_le_ofReal ?_
        have h₁ : ((2:ℝ)^v)^3 ≤ ((2:ℝ)^t)^12 * ((2:ℝ)^v)^3 := le_mul_of_one_le_left hN.le hX
        have h₂ : (32:ℝ)^3 ≤ K := by simp only [K]; linarith
        calc B₀*(32^3*((2:ℝ)^v)^3) ≤ B₀*(K*(((2:ℝ)^t)^12 * ((2:ℝ)^v)^3)) := by gcongr
          _ = _ := by ring
  refine ⟨fun j t s hjt h4 hs _ => ⟨fun _ => 1,fun _ => zero_le_one,fun b _ => ?_,hsum t⟩,
    fun s hs _ => ⟨fun _ => 1,fun _ => zero_le_one,fun b _ => hT' h.ready.intact.origin h.ready.intact.upper b _,
      hsum v⟩,?_,?_,fun i u hiu => ?_,fun i u hiu hu hin => ?_⟩
  · refine hT h.ready.intact.origin h.ready.intact.upper b _ j ?_
    rw [show 4 = 2^2 by norm_num,← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · have := hend (a := K₁) (a' := 1) (by simp only [K]; linarith) ((load_scale S.graph (σ := σ) hq hτ).trans
      (mul_le_mul' le_rfl (hk₁ S v h.ready h.pristine h.record σ)))
    rwa [one_mul] at this
  · have := hend (a := K₄) (a' := 1) (by simp only [K]; linarith) ((final_end S.graph (σ := σ) hq
      (hlm.mul hlm) hτ).trans (mul_le_mul' le_rfl (hk₄ S v h.ready h.pristine h.record σ)))
    rwa [one_mul] at this
  · have := hend (a' := (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β)) (by
      have h₁ : K₂ ≤ K := by simp only [K]; linarith
      have h₂ : 0 ≤ (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β) := by positivity
      calc _ = (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β) * K₂ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ h₂) ((final_end S.graph (σ := σ) hq
      (measurable_crossing _ _ _ _ _ _) hτ).trans (mul_le_mul' le_rfl
        (hk₂ S v i u h.ready h.pristine h.record hiu σ).2))
    refine this.trans_eq (congrArg (ENNReal.ofReal · * _) (by ring))
  · have hm : ∀ w, Measurable fun r => (medium hν v S hq).size (shed S v i ρ r) *
        leg S.graph (Adaptive.onPanel S v) w r :=
      fun w => (size_measurable (medium hν v S hq) (shed_seen S v i ρ)).mul (measurable_leg S.graph _ w)
    have h₁ : mass S.graph σ (l.map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞))
        (fun u r => (medium hν v S hq).size (shed S v i ρ r) * leg S.graph τ u r) S.q ≤
        ENNReal.ofReal B₀ * mass S.graph σ (l.map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞))
          (fun u r => (medium hν v S hq).size (shed S v i ρ r) * leg S.graph (Adaptive.onPanel S v) u r) S.q := by
      rw [← mass_scale S.graph hm]
      refine mass_mono S.graph hq fun w r _ _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      rw [leg,leg,Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => (mul_le_mul' (hτ y) le_rfl).trans_eq (mul_assoc ..)
    have := hend (a' := ((2:ℝ)^u)^(-γ)) (by
      have h₁ : K₃ ≤ K := by simp only [K]; linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)) (h₁.trans (mul_le_mul' le_rfl
        (hk₃ S v i u h.ready h.pristine h.record hiu hu hin σ)))
    refine this.trans_eq (congrArg (ENNReal.ofReal · * _) (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
