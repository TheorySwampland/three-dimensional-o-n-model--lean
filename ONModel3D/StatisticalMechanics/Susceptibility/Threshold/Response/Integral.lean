module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Retained
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Log

/-! Integral of the logarithmic thermal response in the actual free
state. The countable sum of nonnegative responses is taken in ENNReal,
so its finiteness does not have to be assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response

open MeasureTheory Set PhaseDiagram Synchronous
open scoped ENNReal

variable {X : Reading} {a b β : ℝ}

theorem rate_nonneg (hX : IsTest X) (ha : 0 ≤ a) (hp : 0 < mean X a) (hβ : a ≤ β)
    (B : Finset LatticeBond) : 0 ≤ rate X β B :=
  div_nonneg (raw_nonneg hX (ha.trans hβ) B) (hp.le.trans (mean_mono hX ha hβ))

theorem integral_rate_le (hX : IsTest X) (ha : 0 ≤ a) (hab : a ≤ b) (hp : 0 < mean X a)
    (B : Finset LatticeBond) :
    IntegrableOn (fun β => rate X β B) (Ioc a b) ∧
      (∫ β in Ioc a b, rate X β B) ≤ Real.log (mean X b / mean X a) :=
  integral_div_le_log (f := mean X) (g := fun β => raw X β B) hab
    (fun _ hx _ _ h => mean_mono hX (ha.trans hx.1) h) hp (retained hX ha hab B).1
    (fun _ hx => raw_nonneg hX (ha.trans hx.1) B)
    (fun _ hx => (retained hX ha hx.1 B).2)

/-- Full free-lattice response, including every nearest-neighbour bond. -/
def total (X : Reading) (β : ℝ) : ℝ≥0∞ :=
  ∑' e : LatticeBond, ENNReal.ofReal (rate X β {e})

theorem ofReal_rate (hX : IsTest X) (ha : 0 ≤ a) (hp : 0 < mean X a) (hβ : a ≤ β)
    (B : Finset LatticeBond) :
    ENNReal.ofReal (rate X β B) = ∑ e ∈ B, ENNReal.ofReal (rate X β {e}) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => rate_nonneg hX ha hp hβ {e})]
  simp only [rate_eq_sum, Finset.sum_singleton]

theorem ofReal_rate_le_total (hX : IsTest X) (ha : 0 ≤ a) (hp : 0 < mean X a) (hβ : a ≤ β)
    (B : Finset LatticeBond) : ENNReal.ofReal (rate X β B) ≤ total X β := by
  rw [ofReal_rate hX ha hp hβ B]
  exact sum_le_tsum B

/-- The logarithmic bound holds before discarding any exceptional temperatures. -/
theorem integral_total_le (hX : IsTest X) (ha : 0 ≤ a) (hab : a ≤ b) (hp : 0 < mean X a) :
    AEMeasurable (total X) (volume.restrict (Ioc a b)) ∧
      (∫⁻ β in Ioc a b, total X β) ≤ ENNReal.ofReal (Real.log (mean X b / mean X a)) := by
  let g (e : LatticeBond) (β : ℝ) := ENNReal.ofReal (rate X β {e})
  have hm (e : LatticeBond) : AEMeasurable (g e) (volume.restrict (Ioc a b)) :=
    (integral_rate_le hX ha hab hp {e}).1.aemeasurable.ennreal_ofReal
  refine ⟨AEMeasurable.tsum hm, ?_⟩
  change (∫⁻ β in Ioc a b, ∑' e, g e β) ≤ _
  rw [lintegral_tsum hm, tsum_eq_iSup_sum]
  refine iSup_le fun B => ?_
  obtain ⟨hi, hu⟩ := integral_rate_le hX ha hab hp B
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun β => rate X β B) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ using
      rate_nonneg hX ha hp hβ.1.le B
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hu)
  rw [ofReal_integral_eq_lintegral_ofReal hi hn, ← lintegral_finsetSum' B (fun e _ => hm e)]
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ using
    (ofReal_rate hX ha hp hβ.1.le B).symm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response
end
