module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Absolute

/-!
# Vanishing of double contact

The magnetic dimension lies strictly below three quarters. Thus two
localized rows suffice for decay even after the stress normalization.
The radii can be the physical half-width or a larger fractional power.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

open Slice

/-- Common rate for a double-contact radius proportional to a power of
the physical half-width. All integer resolutions are included. -/
theorem split_near_power (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3)
    (B : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d)
    {γ : ℝ} (hγ : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing),
      (∀ (R : ℕ+) (m : Config 2 (n+1) → ℝ), (∀ Y, |m Y| ≤ 1) →
        (∀ Y, m Y ≠ 0 → NearPair (d * t.val ^ γ) Y) →
          |splitLattice ν Δ B z t R f A m| ≤ C * t.val ^ (2*Δ - 3 - p + γ*(6 - 2*p))) ∧
      (∫ q in {q : Point 2 × Config 2 n | NearPair (d * t.val ^ γ) (Fin.cons q.1 q.2)},
        |magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q|) ≤
          C * t.val ^ (2*Δ - 3 - p + γ*(6 - 2*p)) := by
  obtain ⟨C,hC,hc⟩ := splitLattice_near_bound hν hS h hp hp' B hf hA hd
  obtain ⟨D,hD,hd'⟩ := magneticSplit_set_near hν hS h hp hp' B hf hA hd
  refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hc, hd', eventually_le_atBot (⟨1, one_pos⟩ : Spacing)] with t ht ht' h1
  have hle : t.val ≤ t.val ^ γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge t.property h1 hγ
  have hpw := Real.rpow_nonneg t.property.le (2*Δ - 3 - p + γ*(6 - 2*p))
  have he : t.val ^ (2*Δ - 3 - p + γ*(6 - 2*p)) =
      t.val ^ (2*Δ - 3 - p) * (t.val ^ γ) ^ (6 - 2*p) := by
    rw [Real.rpow_add t.property, Real.rpow_mul t.property.le]
  rw [he] at hpw ⊢
  exact ⟨fun R m hm hn => (ht _ hle R m hm hn).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hpw),
    (ht' _ (t.property.trans_le hle)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpw)⟩

/-- At the physical width every positive exponent below `3 - 4*Δ`
is available. No lower bound on the number of lattice sites between
the probes is required beyond a positive integer radius. -/
theorem split_near_decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 3 - 4*Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing),
      (∀ (R : ℕ+) (m : Config 2 (n+1) → ℝ), (∀ Y, |m Y| ≤ 1) →
        (∀ Y, m Y ≠ 0 → NearPair (d*t.val) Y) →
          |splitLattice ν Δ B z t R f A m| ≤ C * t.val ^ δ) ∧
      (∫ q in {q : Point 2 × Config 2 n | NearPair (d*t.val) (Fin.cons q.1 q.2)},
        |magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q|) ≤
          C * t.val ^ δ := by
  let p := (3 + 2*Δ - δ)/3
  have hp : 2 * Δ < p := by unfold p; linarith
  have hp' : p < 3 := by unfold p; linarith [h.upper]
  have he : 2*Δ - 3 - p + 1*(6 - 2*p) = δ := by unfold p; ring
  simpa only [he, Real.rpow_one] using
    split_near_power hν hS h hp hp' B hf hA hd (γ := 1) le_rfl

/-- A moving lattice cutoff can be discarded in the limit, even when
the integer widths stay bounded. -/
theorem splitLattice_near_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d)
    {ι : Type*} {L : Filter ι} {t : ι → Spacing} (ht : Tendsto t L atBot)
    (R : ι → ℕ+) {m : ι → Config 2 (n+1) → ℝ} (hm : ∀ᶠ a in L, ∀ Y, |m a Y| ≤ 1)
    (hn : ∀ᶠ a in L, ∀ Y, m a Y ≠ 0 → NearPair (d*(t a).val) Y) :
    Tendsto (fun a => splitLattice ν Δ B z (t a) (R a) f A (m a)) L (𝓝 0) := by
  have hδ : 0 < 3/4 - Δ := sub_pos.mpr h.upper
  obtain ⟨C, _, hc⟩ := split_near_decay hν hS h B hf hA hd hδ (by linarith)
  have hp := (tendsto_spacing_zero.comp ht).rpow_const (p := 3/4 - Δ) (Or.inr hδ.le)
  rw [Real.zero_rpow hδ.ne'] at hp
  have hlim := hp.const_mul C
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [ht.eventually hc,hm,hn] with a ha hb hs
  rw [Real.norm_eq_abs]
  exact ha.1 (R a) (m a) hb hs

/-- Uniform absolute vanishing on the entire double-contact region. -/
theorem magneticSplit_near_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    Tendsto (fun t : Spacing =>
      ∫ q in {q : Point 2 × Config 2 n | NearPair (d*t.val) (Fin.cons q.1 q.2)},
        |magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q|) atBot (𝓝 0) := by
  have hδ : 0 < 3/4 - Δ := sub_pos.mpr h.upper
  obtain ⟨C, _, hc⟩ := split_near_decay hν hS h B hf hA hd hδ (by linarith)
  have hp := tendsto_spacing_zero.rpow_const (p := 3/4 - Δ) (Or.inr hδ.le)
  rw [Real.zero_rpow hδ.ne'] at hp
  have hlim := hp.const_mul C
  rw [mul_zero] at hlim
  exact squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    (hc.mono fun _ ht => ht.2) hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
