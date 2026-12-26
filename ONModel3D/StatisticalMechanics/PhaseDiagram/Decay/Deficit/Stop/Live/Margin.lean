module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Band
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Mask

/-! The low-order test before completing a face. The other half of the
allowance pays for the final sweep, as in onset/last.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open Report Ladder
open Schatten (norm)
open scoped Classical

variable {Ω : Type} {s w : ℝ} {R K : ℕ}

/-- The current cumulants at positions whose final report has not yet been read. -/
def Margin (P : Protocol ↥(slab s w R) K) (m k : ℕ)
    (E : (Ω → ℝ) → ℝ) (Q : ↥(slab s w R) → Ω → ℝ) (δ : ℝ) : Prop :=
  ∀ U : Set ↥(slab s w R), (∀ x ∈ U, Endpoint.count P.site x k < m) →
    ∀ e : ℕ, e = 2 ∨ e = 3 → ∀ (a : Fin e) (I : Tag R),
      norm 4 (unfold a (Tensor.restrict a (I.region s w)
        fun x => if ∀ i, x i ∈ U then Tensor.joint E Q x else 0)) ≤ I.width ^ (δ/2) / 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
