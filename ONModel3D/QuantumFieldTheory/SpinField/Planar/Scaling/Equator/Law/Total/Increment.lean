module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total.Tail

/-! The extended slope can be infinite on an exceptional set. Giving
it a positive real value there preserves all pointwise zeros and does
not change any orbit integral. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total

open Filter MeasureTheory Set
open scoped Topology ENNReal

variable {X : Type*} {K : Set X} {S : ℝ → X → X} {φ : X → ℝ≥0∞} {δ : X → ℝ}

theorem tail_integral (hi : ∀ P ∈ K, ∀ t, S t P ∈ K)
    (hf : ∀ P ∈ K, remaining S φ P ≠ ∞)
    (hd : ∀ P ∈ K, φ P ≠ ∞ → δ P = (φ P).toReal)
    {P : X} (hP : P ∈ K) (ha : ∀ t u, S (t + u) P = S t (S u P))
    (hm : Measurable (fun u => φ (S u P))) (t : ℝ) :
    IntegrableOn (fun u => δ (S u P)) (Ioi t) ∧
      (∫ u in Ioi t, δ (S u P)) = (remaining S φ (S t P)).toReal := by
  have hfin := hf _ (hi P hP t)
  rw [translate ha hm t] at hfin ⊢
  have hlt := ae_lt_top hm hfin
  have he : (fun u => δ (S u P)) =ᵐ[volume.restrict (Ioi t)] fun u => (φ (S u P)).toReal :=
    hlt.mono fun u hu => hd _ (hi P hP u) hu.ne
  exact ⟨(integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin).congr he.symm,
    (integral_congr_ae he).trans (integral_toReal hm.aemeasurable hlt)⟩

theorem increment [TopologicalSpace X] (hi : ∀ P ∈ K, ∀ t, S t P ∈ K)
    (hz : ∀ P ∈ K, S 0 P = P) (ha : ∀ P ∈ K, ∀ t u, S (t + u) P = S t (S u P))
    (hc : ∀ P ∈ K, Continuous (fun t => S t P))
    (hl : LowerSemicontinuousOn φ K) (hf : ∀ P ∈ K, remaining S φ P ≠ ∞)
    (hn : ∀ P ∈ K, 0 ≤ δ P) (hp : ∀ P ∈ K, 0 < δ P ↔ 0 < φ P)
    (hd : ∀ P ∈ K, φ P ≠ ∞ → δ P = (φ P).toReal) :
    Increment K S (potential S φ) δ where
  invariant := hi
  nonneg := hn
  lower := by
    intro P hP t ht
    have hv := (hp _ (hi P hP t)).mp ht
    exact (lower_orbit hi hc hl hP t 0 hv).mono fun u hu => (hp _ (hi P hP u)).mpr hu
  integrable := by
    intro P hP a b
    have hm := (lower_orbit hi hc hl hP).measurable
    exact intervalIntegrable_iff.mpr
      ((tail_integral hi hf hd hP (ha P hP) hm (min a b)).1.mono_set Ioc_subset_Ioi_self)
  increment := by
    intro P hP t
    have hm := (lower_orbit hi hc hl hP).measurable
    have h₀ := tail_integral hi hf hd hP (ha P hP) hm 0
    have h₁ := tail_integral hi hf hd hP (ha P hP) hm t
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' h₀.1 h₁.1, h₀.2, h₁.2, hz P hP]
    unfold potential
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total
