module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Integrable
import Mathlib.Tactic

/-! Integrate the pointwise cost estimate against a supported law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess

open MeasureTheory Finset Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b C K R s θ : ℝ}
  {q : Base N V E} {ω : World N V E m} {z z' : Snapshot N V E}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a t : E → ℝ}

variable {ν : Measure (World N V E m)}
  (w : Difference.Window b (2*C) R) (G : Graph N V E) (a : E → ℝ)
  (h : Balance.Support (2*C) R ν) (hs : s ∈ Ito.slab b)

variable [IsProbabilityMeasure ν]
include w h hs

theorem coefficient (hk : k ≤ m)
    (hL : b * Likelihood.L C K ≤ 1/2097152) (hη : η b R ≤ 1/2097152)
    (rev : Bool) (i : Side E) (l : Fin 2) :
    Likelihood.L C K * (∫ ω, |high G a b C R s rev i l (now ω k)| ∂ν) +
      η b R * (∫ ω, count G a s i (now ω k) ∂ν) ≤
    (∫ ω, Difference.cost G a b s (now ω k) i ∂ν) / 524288 + 8 * η b R * (1+C) := by
  have hh := (integrable_high w G a h hs hk rev i l).abs.const_mul (Likelihood.L C K)
  have hc := (integrable_count w G a h hs k i).const_mul (η b R)
  have hu := (integrable_cost w G a h hs hk i).div_const 524288
  have he : ∀ᵐ ω ∂ν, Likelihood.L C K * |high G a b C R s rev i l (now ω k)| +
      η b R * count G a s i (now ω k) ≤
      Difference.cost G a b s (now ω k) i / 524288 + 8 * η b R * (1+C) :=
    h.ae.mono fun _ hw => pointwise w G a hs (Balance.snapshot_mem hw hk) hL hη rev i l
  have hr := integral_mono_ae (hh.add hc) (hu.add (integrable_const _)) he
  simp only [Pi.add_apply] at hr
  rw [integral_add hh hc,integral_add hu (integrable_const _),integral_const_mul,
    integral_const_mul,integral_div,integral_const,probReal_univ,one_smul] at hr
  exact hr

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess
end
