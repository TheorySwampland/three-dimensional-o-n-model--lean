module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Last

/-! Angular transfer at fixed total squared radii. The initial angular gain
and the face differences are evaluated under the first marginal. Only the
raised endpoint, the count of exceptional sites and the retained velocity
use the actual coupling. See centerstep/transfer.md and assembly.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open MeasureTheory
open Transport (point IsPlan)
open Split (Box law avg plus minus plus_weight minus_weight)
open Moderate.Exchange (tableGain continuous_tableGain)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {D b h M L η : ℝ} {d : V → ℝ}
  {π : Measure ((V → ℝ) × (V → ℝ))}

/-- The conditional comparison, with two independent shifts for the
ordered marginals and for the angular gain being transferred. -/
theorem transfer_plan (hn : Network u v J D) (hd : Box d) (s₀ : E → ℝ)
    (ht : ∀ e, |t e| ≤ 1/2) (hb : 0 < b) (hh : 0 < h) (hh' : h ≤ b) (hM : 0 < M) (hL : 0 ≤ L)
    (hπ : IsPlan (law d (plus u v J s₀ d)) (law d (minus u v J s₀ d)) π)
    (ho : ∀ᵐ z ∂π, z.2 ≤ z.1) (hη : η ∈ Set.Icc (0:ℝ) (1/2)) :
    avg d (plus u v J s₀ d) (tableGain u v J t) ≤
      (∫ z, tableGain u v J t (raised (bad h z) d z.2) ∂π) +
      D ^ 2 / 2 * (∫ z, ((bad h z).card : ℝ) ∂π) + 2 * η * endpoint D * Fintype.card V +
      (∫ s in Set.Icc η (1-η), ∫ z, via u v J t b d h (Heat.truncated h) s z ∂π) +
      M⁻¹ * ((∫ s in Set.Icc η (1-η),
        ∫ w, price u v J (fun e => 2*t e) d L w ∂π.map (point s)) +
        L * (∫ z, ((bad h z).card : ℝ) ∂π)) +
      (M⁻¹ * Angular.price D (2*M)) *
        (2 * ∑ i, avg d (plus u v J s₀ d)
          (fun w => min (w i) (2*b) - min ((d-w) i) (2*b))) := by
  have hp := plus_weight u v hn.strength s₀ d
  have hq := minus_weight u v hn.strength s₀ d
  have := hp.prob hd
  have := hπ.probability
  have hz := hπ.ae_prod (hp.ae_mem hd) (hq.ae_mem hd)
  have ht' := transfer_mean hn hd ht hb hh hh' hM hL hz ho hη
  rw [hπ.integral_fst (continuous_tableGain hn.strength _).aestronglyMeasurable,
    edge_integral hn hd s₀ b hπ] at ht'
  exact ht'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
