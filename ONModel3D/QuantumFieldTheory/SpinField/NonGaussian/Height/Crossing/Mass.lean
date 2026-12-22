module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Estimate

/-! The initial and final bounds are for the same endpoint sum and
the same screened measure. The first crossing argument is applied
pointwise to the entire realization of the height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing

open MeasureTheory Bridge Threshold Budget
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ : Finset Site} {L R D : ℕ} {a b : ↥Λ} {U c r : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {l : List Segment} {E : Event ↥Λ Ω}

def volume (μ : Measure Ω) (a : ↥Λ) (L R : ℕ) (r : ℝ) (l : List Segment)
    (E : Event ↥Λ Ω) (i : ℕ) :=
  mass μ (ends Λ L R) (ordinary (freeGraph betaChi_pos.le Λ) 1 a) r l E i

theorem incoming (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (ha : a.val = -pole D R) (L : ℕ) :
    volume μ a L R r l E 0 ≤
      ENNReal.ofReal (Critical.slidingConstant * (↑(L+1+D:ℕ):ℝ)^2 * boxSum ν R) := by
  rw [volume,mass_zero]
  exact initial_mass hν hR ha L

theorem outgoing (hν : IsFreeBoundaryState betaChi ν) (hR : 2 ≤ R) (hD : 2 ≤ D)
    (ha : a.val = -pole D R) (hb : b.val = pole D R) (hc : 0 < c)
    (hconf : ENNReal.ofReal (c * boxDensity ν R) ≤ ∑' w, confined a b L R w)
    {f : Ω → Site → ℝ} (hf : ∀ ω, Profile (f ω) R U) (hu : 0 < U)
    (hmeas : ∀ s ∈ l, ∀ j w, MeasurableSet (E s j w))
    (hpeak : ∀ ω, ∀ j ∈ ends Λ L R, ∀ w,
      Peak (fun x : ↥Λ => f ω x.val) j w → ∀ s ∈ l, ω ∈ E s j w) :
    ENNReal.ofReal ((R:ℝ)/U) ≤ ENNReal.ofReal (expense c) * volume μ a L R r l E l.length := by
  have hm (j : ↥Λ) (w : List ↥Λ) : Measurable (weight r l E j w) :=
    measurable_weight fun s hs => hmeas s hs j w
  rw [volume,mass,List.take_length,total_eq_lintegral (fun j _ w => hm j w),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hconst : ENNReal.ofReal ((R:ℝ)/U) = ∫⁻ _ω, ENNReal.ofReal ((R:ℝ)/U) ∂μ := by simp
  rw [hconst]
  exact lintegral_mono fun ω => fixed hν hR hD ha hb hc hconf (hf ω) hu
    (fun j w => weight r l E j w ω) (fun j hj w h => (weight_eq_one (hpeak ω j hj w h)).ge)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing
end
