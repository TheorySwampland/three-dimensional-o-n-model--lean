module

public import ONModel3D.StatisticalMechanics.CenterKernel.OnSegment
public import ONModel3D.StatisticalMechanics.CenterKernel.Segment
public import ONModel3D.StatisticalMechanics.CenterKernel.Restriction
import ONModel3D.StatisticalMechanics.CenterKernel.Scale

/-! Uniform separation of all long subintervals of a deterministic
macroscopic segment, for every coupling of the segment marginals and
also every coupling of the two whole laws. This is center-kernel/rigid.md
(2) via latent.md, line 63. The segment is chosen before the coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {δ : ℝ} {a b j j₀ : ℕ}

namespace Comparison

variable (c : Comparison N)

def allPlans (a b : ℕ) (ε d : ℝ) : Prop :=
  ∀ π, Plan (c.band a b) c.left c.right π →
    d ≤ π.toMeasure.real {z | c.separated a b ε d (fillRegion (c.band a b) c.ω z.1)
      (fillRegion (c.band a b) c.ω z.2)}

theorem full {ε d : ℝ} (h : c.allPlans a b ε d)
    {ρ : ProbabilityMeasure (SpinConfiguration N × SpinConfiguration N)}
    (h₁ : ρ.toMeasure.map Prod.fst = c.left.toMeasure)
    (h₂ : ρ.toMeasure.map Prod.snd = c.right.toMeasure) :
    d ≤ ρ.toMeasure.real {z | c.separated a b ε d z.1 z.2} := by
  have hπ := h _ (plan_restrictPair (c.band a b) h₁ h₂)
  have hf := (continuous_fill (N := N) (c.band a b) c.ω).measurable
  have ha := (c.measurableSet_separated a b ε d).preimage (hf.prodMap hf)
  refine (hπ.trans_eq (real_restrictPair _ ρ ha)).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro z hz u v hu huv hv hn
  rw [← distance_fill_read (c.band_mono hu hv) c.ω]
  exact hz u v hu huv hv hn

end Comparison

theorem simultaneous {β ε : ℝ} (hβ : 0 < β) (hd : 0 < δ) (he : 0 < ε)
    (hj : 1 ≤ j₀) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ L : ℕ in atTop,
      ∀ c : Comparison N, c.β = β → c.L = L → δ ≤ c.gap j₀ →
        ∃ a b : ℕ, L/8 ≤ a ∧ a ≤ b ∧ b ≤ L/4 ∧ d * L ≤ ((b-a:ℕ):ℝ) ∧
          c.allPlans a b ε d := by
  obtain ⟨q,hq,hseg⟩ := eventually_segment (η := δ^6/64) (by positivity)
  let d := min q (min (δ^2/8) (δ^4 * ε / (128*β)))
  have hq' : d ≤ q := min_le_left _ _
  have hp : d ≤ δ^2/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hd' : d ≤ δ^4 * ε / (128*β) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, by unfold d; positivity, ?_⟩
  filter_upwards [hseg, good_separated (N := N) hβ hd he, eventually_scale hd,
    eventually_ge_atTop (8*j₀)] with L hs hg hl hj' c hc he' ht
  have hβ' : 0 ≤ c.β := hc ▸ hβ.le
  obtain ⟨a,b,ha,hab,hb,hq'',hval⟩ := hs c.value c.value_nonneg
    (fun j h₁ h₂ => c.value_le hβ' (hl.2.2.1.trans h₂)
      ((Nat.succ_le_succ h₁).trans (he' ▸ hl.2.2.2.1)))
  refine ⟨a,b,ha,hab,hb,(mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg _)).trans hq'',?_⟩
  have h₁ : j₀ ≤ a := (show j₀ ≤ L/8 by omega).trans ha
  have h₂ : b+1 ≤ L := (Nat.succ_le_succ hb).trans hl.2.2.2.1
  intro π hπ
  refine (hp.trans (c.good_le hβ' hj h₁ hab (he' ▸ h₂) hd ht hval hπ)).trans
    (measureReal_mono ?_ (measure_ne_top _ _))
  exact fun _ hz => hg c hc he' a b (hj.trans h₁) h₂ d hd' _ _ hz

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
