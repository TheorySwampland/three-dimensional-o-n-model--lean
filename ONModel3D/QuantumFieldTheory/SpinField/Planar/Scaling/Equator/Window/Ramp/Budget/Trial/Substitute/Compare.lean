module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Triangle
import Mathlib.Tactic.Linarith

/-! Integrating the simultaneous comparison along the line between two
outer-wall priors. The input derivative is taken before either output
is observed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory Set

variable {Z X : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : Measure Z} [IsFiniteMeasure ρ] {m g : Z → Fin 2 → ℝ}
    {c B e ε t : ℝ}

namespace Prior

variable (p q : Prior ρ)

theorem mean_bound (hm : ∀ i, Continuous fun z => m z i)
    (hm' : ∀ z i, |m z i| ≤ 1 / 4) (i : Fin 2) : |p.mean m i| ≤ 1 / 4 := by
  rw [mean, ← integral_law p (fun z => m z i)]
  have hi : Integrable (fun z => m z i) p.law :=
    (hm i).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono hi.abs (integrable_const _) (fun z => hm' z i)).trans_eq (by simp))

variable [TopologicalSpace X] {k r : Z → X → ℝ} {b : X → Fin 2 → ℝ}

theorem out_pos (hk : Continuous k.uncurry) (hpos : ∀ z x, 0 < k z x) (x : X) :
    0 < p.out k x := by
  rw [out, ← integral_law p (fun z => k z x)]
  have h : Continuous (fun z => k z x) := hk.comp (continuous_id.prodMk continuous_const)
  rw [integral_pos_iff_support_of_nonneg (fun z => (hpos z x).le)
    (h.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have he : Function.support (fun z => k z x) = Set.univ :=
    Set.eq_univ_of_forall fun z => (hpos z x).ne'
  rw [he, measure_univ]
  exact zero_lt_one

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X] [SecondCountableTopology Z]

omit [SecondCountableTopology Z] in
theorem out_continuous (hk : Continuous k.uncurry) : Continuous (p.out k) := by
  have h : Continuous (Function.uncurry fun x z => p.d z * k z x) :=
    (p.cont.comp continuous_snd).mul (hk.comp continuous_swap)
  simpa only [out, Measure.restrict_univ] using!
    (continuous_parametric_integral_of_continuous (μ := ρ) h isCompact_univ)

variable [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

omit [BorelSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [SecondCountableTopology Z] [IsProbabilityMeasure μ] in
theorem response_eq (ht : t ∈ Icc (0 : ℝ) 1) (hk : Continuous k.uncurry) :
    response (p.path q ht).law μ (p.direction q t) k = fisher μ (p.out k) (q.out k) t := by
  unfold response fisher
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have hc : Continuous (fun z => k z x) := hk.comp (continuous_id.prodMk continuous_const)
  dsimp only
  rw [p.difference q ht hc, p.prediction q ht hc]
  rfl

/-- Compare the information in the inner wall and a pair of trial signs
for two priors supported on good inputs. Both densities use the same
finite reference, which need not itself have total mass one. -/
theorem compare (hk : Continuous k.uncurry) (hr : Continuous r.uncurry)
    (hm : ∀ i, Continuous fun z => m z i) (hm' : ∀ z i, |m z i| ≤ 1 / 4)
    (hpos : ∀ z x, 0 < k z x)
    (hu : ∀ᵐ z ∂ρ, ∀ x, r z x ∈ Icc (1 / 2) 2)
    (hl : ∀ᵐ z ∂ρ, Relay.loss μ (k z) (r z) ≤ ε)
    (hc : 0 < c) (hb : ∀ x i, |b x i| ≤ B)
    (ha : ∀ᵐ z ∂ρ, ∀ x, r z x = 1 + ∑ i, b x i * g z i)
    (he : ∀ᵐ z ∂ρ, ∀ i, |m z i - c * g z i| ≤ e) :
    divergence μ (p.out k) (q.out k) ≤ 128 * (B / c) ^ 2 * bitCost (p.mean m) (q.mean m) +
      (100 * ε + 128 * (B / c) ^ 2 * e ^ 2) * divergence ρ p.d q.d := by
  let a := 64 * (B / c) ^ 2 * ∑ i, (p.mean m i - q.mean m i) ^ 2
  have hs : a / 2 ≤ 128 * (B / c) ^ 2 * bitCost (p.mean m) (q.mean m) := by
    have hh := magnetic_lower (p.mean_bound hm hm') (q.mean_bound hm hm')
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (B / c))]
  apply le_trans _ (add_le_add_left hs _)
  apply integrate (p.out_continuous hk) (q.out_continuous hk)
    (p.out_pos hk hpos) (q.out_pos hk hpos) p.cont q.cont p.pos q.pos
  intro t ht
  have hs' : (p.path q ht).law ≪ ρ := withDensity_absolutelyContinuous _ _
  have h := square (p.direction_continuous q ht) (p.zero q ht) hk hr hm
    (fun z x => (hpos z x).le) (hs'.ae_le hu) (hs'.ae_le hl)
    hc hb (hs'.ae_le ha) (hs'.ae_le he)
  rw [p.response_eq q ht hk, p.variance q ht, magnet] at h
  have eq (i : Fin 2) : (∫ z, p.direction q t z * m z i ∂(p.path q ht).law) =
      p.mean m i - q.mean m i := p.difference q ht (hm i)
  simp_rw [eq] at h
  exact h

end Prior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
