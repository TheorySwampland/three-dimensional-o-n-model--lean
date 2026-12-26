module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Coefficient
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Support
import Mathlib.Tactic

/-! Apply Gaussian integration by parts before rotating the base. The
underlying innovation and its direction are unchanged by this rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess

open MeasureTheory Finset Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b C K R s θ : ℝ}
  {q : Base N V E} {ω : World N V E m} {z z' : Snapshot N V E}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a t : E → ℝ}

variable {Δ : ℝ} (w : Difference.Window b (2*C) R) (a : E → ℝ) (θ : ℝ)
  (h : Resample.Valid G t m Δ C R) (hm : (m:ℝ)*Δ ≤ b)
  (hexp : Real.exp (Likelihood.L C K * (2*R)) ≤ 2)

include h
theorem mapped_probability (K : ℝ) : IsProbabilityMeasure ((Resample.law G t m Δ C K R).map (Rotation.world G θ)) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_world G θ m).measurable.aemeasurable).mpr
    (h.probability K)

theorem mapped_support (K : ℝ) : Balance.Support (2*C) R ((Resample.law G t m Δ C K R).map (Rotation.world G θ)) :=
  support G θ h.radius.le (h.good K)

include w hm hexp

theorem transfer (hs : s ∈ Ito.slab b) (rev : Bool) (j : Fin m) (i : Side E) (l : Fin 2) :
    |∫ ω, signed G a b C R s rev j i l ω ∂((Resample.law G t m Δ C K R).map (Rotation.world G θ))| ≤
    Δ * (Likelihood.L C K * (∫ ω, |high G a b C R s rev i l (now ω (Balance.node rev j))|
        ∂((Resample.law G t m Δ C K R).map (Rotation.world G θ))) +
      η b R * ∫ ω, count G a s i (now ω (Balance.node rev j)) ∂((Resample.law G t m Δ C K R).map (Rotation.world G θ))) := by
  have := mapped_probability θ h K
  have hu := mapped_support θ h K
  have hi := integrable_signed w G a hu hs rev j i l
  have ht := (integrable_high w G a hu hs (Balance.node_le rev j) rev i l).abs
  have hc := integrable_count w G a hu hs (Balance.node rev j) i
  have hv := (continuous_world G θ m).measurable.aemeasurable (μ := Resample.law G t m Δ C K R)
  rw [integral_map hv hi.aestronglyMeasurable,integral_map hv ht.aestronglyMeasurable,
    integral_map hv hc.aestronglyMeasurable]
  exact Integrate.bound h (test w G a θ hs rev j i l) w.hb hm (horizon w)
    (short w) hexp (by norm_num) (hi.comp_aemeasurable hv) (ht.comp_aemeasurable hv)
      (hc.comp_aemeasurable hv)

theorem coordinate (hL : b * Likelihood.L C K ≤ 1/2097152) (hη : η b R ≤ 1/2097152)
    (hs : s ∈ Ito.slab b) (rev : Bool) (j : Fin m) (i : Side E) (l : Fin 2) :
    |∫ ω, signed G a b C R s rev j i l ω ∂((Resample.law G t m Δ C K R).map (Rotation.world G θ))| ≤
    Δ * ((∫ ω, Difference.cost G a b s (now ω (Balance.node rev j)) i
        ∂((Resample.law G t m Δ C K R).map (Rotation.world G θ))) / 524288 + 8 * η b R * (1+C)) := by
  have := mapped_probability θ h K
  exact (transfer w a θ h hm hexp hs rev j i l).trans (mul_le_mul_of_nonneg_left
    (coefficient w G a (mapped_support θ h K) hs (Balance.node_le rev j) hL hη rev i l) h.size.le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess
end
