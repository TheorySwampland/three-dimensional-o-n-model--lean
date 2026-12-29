module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Receipt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Fixed-angle comparison of the moving circular cap with its two
comparison arms. The estimate is uniform in the lattice scale, the
time cutoff, the history and the two openings on the stated ranges. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set Real MeasureTheory
open scoped ENNReal
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Probe Loop.Probe.Tip.Chart

variable {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ}
    {M α U B T p D : ℝ}

private theorem one_end (hp : Small p) (hb : p ≤ 1/100000)
    (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hm : ExteriorMonotone S) (hT : 0 ≤ T)
    (hρ : ∀ᵐ k ∂ρ.toMeasure, k ∈ Ioo (1:ℝ) 2)
    (hd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ρ.toMeasure ≤ C • (volume : Measure ℝ))
    (j : End) (hD : 0 ≤ D) (h : ∀ {N : ℝ} (hN : 0 < N), (Chord.panel hp hb hN j).price S ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u b a : ℝ},
      u ∈ Ioc 0 (π/2) → 32*p ≤ u/10 → b < π → 32*p ≤ tan (b/2)^2/5 →
      a ≤ p/200 → a ≤ b → ∀ s : ℝ,
      (∫ z, scale s z ^2 * Chord.bill S j u b a z.2 (scale s z) ∂product ρ T) ≤ C := by
  obtain ⟨K,hK,hK'⟩ := Chart.measured hp j hT hρ hd
  have hprice := div_nonneg hD (Chord.speed hp).le
  refine ⟨_,mul_nonneg hK hprice,?_⟩
  intro u b a hu hv hb' hw ha hab s
  obtain ⟨F,hF⟩ := Chord.bill_bound hs j u b a
  exact hK' _ F _ s (Chord.bill_measurable S j u b a) hF hprice fun _ hN =>
    Chord.bill_radial hp hb hs hf he hm hN (h hN) hu hv hb' hw ha hab

theorem fixed_chord (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hm : ExteriorMonotone S)
    (hα : 0 < α) (h : Shoulder.Estimate S .curved α)
    (hT : 0 ≤ T) (hρ : ∀ᵐ k ∂ρ.toMeasure, k ∈ Ioo (1:ℝ) 2)
    (hd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ρ.toMeasure ≤ C • (volume : Measure ℝ))
    (hU : 0 < U) (hB : 0 < B) :
    ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧
    ∀ u ∈ Icc U (π/2), ∀ b ∈ Ico B π, ∀ a ∈ Ioc 0 A, ∀ s : ℝ, ∀ n : ℕ,
      |test ρ T n s (pointRim S u a) - test ρ T n s (shoulders S b a)| ≤ C*a := by
  obtain ⟨δ,D,hδ,hD,hprice⟩ := Chord.panel_budget hs hm hα h
  obtain ⟨p,hp,hb,hpδ,hpu,hpb,hpt⟩ := Chord.choose hδ hU hB
  have hprice' (j : End) {N : ℝ} (hN : 0 < N) : (Chord.panel hp hb hN j).price S ≤ D :=
    hprice hp hb hN j hpδ
  obtain ⟨K,hK,h₁⟩ := one_end hp hb hs hf he hm hT hρ hd .inner hD (hprice' .inner)
  obtain ⟨L,hL,h₂⟩ := one_end hp hb hs hf he hm hT hρ hd .outer hD (hprice' .outer)
  have hq : ∀ᵐ k ∂ρ.toMeasure, k ∈ Ioo (1/2:ℝ) 2 :=
    hρ.mono fun _ h => ⟨lt_trans (by norm_num) h.1,h.2⟩
  refine ⟨p/200,6*π*(K+L),by linarith only [hp.pos],by positivity,?_⟩
  intro u hu b hβ a ha s n
  have ha' : a ∈ Icc 0 (π/2) := ⟨ha.1.le,by linarith only [ha.2,hb,pi_gt_three]⟩
  have hp' : u ∈ Ioc 0 (π/2) := ⟨hU.trans_le hu.1,hu.2⟩
  have hv : 32*p ≤ u/10 := hpu.trans (div_le_div_of_nonneg_right hu.1 (by norm_num))
  have hab := ha.2.trans (hpb.trans hβ.1)
  have hp₁ := h₁ hp' hv hβ.2 (hpt _ hβ) ha.2 hab s
  have hp₂ := h₂ hp' hv hβ.2 (hpt _ hβ) ha.2 hab s
  refine (Chord.receipt hs hq ha' u b T s n).trans ?_
  rw [mul_right_comm (6*π) (K+L) a]
  exact mul_le_mul_of_nonneg_left (add_le_add hp₁ hp₂) (mul_nonneg (by positivity) ha.1.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
