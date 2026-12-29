module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Comparison
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! A single fixed front interval bounds every smaller endpoint test.
Its speed bound may depend on the chord but not on the final cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Filter MeasureTheory Loop.Probe

variable {p N t u b M a : ℝ} {j : End} {S : Finset Sweep.Site → ℝ}

def expense (S : Finset Sweep.Site → ℝ) (j : End) (R r u b θ : ℝ) :=
  |TwoSided.pressure S (trail j R r u) (Front.point r (-θ)) -
    TwoSided.pressure S (wings j R r b) (Front.point r (-θ))|

theorem expense_local (hs : StripEntropy S M) (j : End) (R r u b c : ℝ)
    (hm : MeasurableSet (trail j R r u)) :
    IntegrableOn (expense S j R r u b) (Ioo 0 c) := by
  have hp : Measurable (fun θ => Front.point r (-θ)) :=
    Front.continuous_point.measurable.comp (measurable_const.prodMk measurable_id.neg)
  have hi {A : Set ℂ} (hA : MeasurableSet A) :
      IntegrableOn (fun θ => TwoSided.pressure S A (Front.point r (-θ))) (Ioo 0 c) := by
    have h : MeasurableSet {w : ℝ × ℂ | w.2 ∈ A} := hA.preimage measurable_snd
    exact Integrable.of_bound (TwoSided.measurable_pressure S
      (K := fun _ => A) h hp).aestronglyMeasurable M (.of_forall fun θ => by
        rw [Real.norm_eq_abs]; exact TwoSided.pressure_bound hs.site _ _)
  exact ((hi hm).sub (hi (wings_measurable j R r b))).abs

theorem expense_le (hp : Small p) (hb : p ≤ 1/100000)
    (hN : 0 < N) (ht : t ∈ range p j)
    (hs : StripEntropy S M) (he : ExteriorDecay S) (hm : ExteriorMonotone S)
    (hu : u ∈ Ioc 0 (π/2)) (hv : 32*p ≤ u/10)
    (hw : 32*p ≤ tan (b/2)^2/5) (ha : a ≤ p/200)
    (h : MeasurableSet (trail j (ratio p j t*(N*t)) (N*t) u)) :
    let r := N*t
    let R := ratio p j t*r
    (1-cos (p/200)) * (∫ θ in Ioo 0 a, expense S j R r u b θ) ≤
      (panel hp hb hN j).slice S r := by
  have h₁ := deflection hp ht
  have h₂ : 0 < p/200 := by linarith only [hp.pos]
  have h₃ : 2*(p/200) ≤ angle p t := by linarith only [h₁.1]
  have h₄ : angle p t ≤ π := by linarith only [h₁.2,hb,pi_gt_three]
  have hi := expense_local hs _ _ _ _ b (p/200) h
  apply le_trans _ ((panel hp hb hN j).subarc (r := N*t) hs hm h₂ h₃ h₄ hi
    (fun _ hθ => tip_price hp hb hN ht hs he hu hv hw h hθ))
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (.of_forall fun _ => abs_nonneg _)
      (Ioo_subset_Ioo le_rfl ha).eventuallySubset) (sub_nonneg.mpr (cos_le_one _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
