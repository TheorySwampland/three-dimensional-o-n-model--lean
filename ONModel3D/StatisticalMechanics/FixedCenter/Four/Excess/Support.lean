module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Definition
import Mathlib.Tactic

/-! Rotation changes only the base. A common bound for both complex
centers gives twice that bound for each rotated center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess

open MeasureTheory Finset Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b C K R s θ : ℝ}
  {q : Base N V E} {ω : World N V E m} {z z' : Snapshot N V E}

variable (G : Graph N V E) (θ : ℝ)

theorem continuous_world (m : ℕ) : Continuous (Rotation.world (m := m) G θ) :=
  (Rotation.continuous_world G).comp (continuous_const.prodMk continuous_id)

theorem continuous_snapshot : Continuous (Rotation.snapshot G θ) :=
  (Rotation.continuous_snapshot G).comp (continuous_const.prodMk continuous_id)

theorem bounded_turn (hq : Flow.Bounded C q) : Flow.Bounded (2*C) (Rotation.turn G θ q) := by
  rintro ⟨e,p⟩
  have hc : 0 ≤ C := (norm_nonneg _).trans (hq (e,p))
  have ht := pow_le_pow_left₀ (norm_nonneg _) (hq (e,true)) 2
  have hf := pow_le_pow_left₀ (norm_nonneg _) (hq (e,false)) 2
  have hs := Rotation.centers_sq θ q.2 e
  change ‖Rotation.centers θ q.2 (e,p)‖ ≤ _
  refine le_of_sq_le_sq ?_ (by positivity)
  cases p
  · linarith only [ht,hf,hs,sq_nonneg ‖Rotation.centers θ q.2 (e,true)‖,sq_nonneg C]
  linarith only [ht,hf,hs,sq_nonneg ‖Rotation.centers θ q.2 (e,false)‖,sq_nonneg C]

theorem in_box (h : Label.Good C R ω) :
    Rotation.world G θ ω ∈ Balance.box N V E m (2*C) R :=
  ⟨bounded_turn G θ h.1,h.2⟩

theorem in_region (h : Label.Good C R ω) (hk : k ≤ m) :
    Rotation.snapshot G θ (now ω k) ∈ Balance.region N V E (2*C) R :=
  Balance.snapshot_mem (in_box G θ h) hk

variable [Fintype V] [Fintype E]

theorem support {μ : Measure (World N V E m)} (hR : 0 ≤ R)
    (h : ∀ᵐ ω ∂μ, Label.Good C R ω) :
    Balance.Support (2*C) R (μ.map (Rotation.world G θ)) := by
  have hu : ∀ᵐ ω ∂μ.map (Rotation.world G θ), ω ∈ Balance.box N V E m (2*C) R :=
    (ae_map_iff (continuous_world G θ m).aemeasurable
      (Balance.box_compact N V E m (2*C) hR).isClosed.measurableSet).mpr
        (h.mono fun _ hw => in_box G θ hw)
  exact ⟨hu.mono (fun _ hw => hw.1),hu.mono (fun _ hw => hw.2)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess
end
