module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism.Conditional

/-! Close the fixed-center argument from a conditional bound with averaged error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large (prismMap action side target uniform torusGain)
open Moderate (planar)
open Moderate.Coupling (Distinct)
open Outer (Table weak strong fourth)
open Five.Path (gap radial)

variable {N : ℕ+} {a b c d : Fin N} {β t q : ℝ}


open Exchange (Cost)
open Closure (slack power scale)
variable {D : ℝ} {A : Cost N D}

def Local (A : Cost N D) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ B : ℝ, 0 < B ∧ ∃ T : ℝ, 0 < T ∧
    ∀ t : ℝ, 0 < t → t < T → t ≤ 1 → ∀ l : ℕ, scale l t ≤ 1 →
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (P : Table N V E),
      Network P.u P.v P.J D → (∀ e, |P.s e| ≤ t) → P.Test C t → Conditional A P t l B

theorem Local.comparison (h : Local A) (hD : 0 ≤ D) : Comparison A := by
  intro C hC
  obtain ⟨B,hB,T,hT,hh⟩ := h C hC
  have hs : 0 ≤ slack := by norm_num [slack]
  refine ⟨B+slack*D,by positivity,T,hT,?_⟩
  intro t ht htt ht' l hl V E _ _ _ P hn hp hex
  exact (hh t ht htt ht' l hl P hn hp hex).pair hn ht ht' hp

theorem Local.free {A : Cost N (6*β)} (h : Local A)
    (hN : 10 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β) :=
  (h.comparison (by positivity)).free hN hβ hz

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism
end
