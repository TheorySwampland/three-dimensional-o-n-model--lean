module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Estimate
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Independent
import Mathlib.Tactic

/-! Uniform excess of the conditional high-frequency trace after adaptive reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
open Record (lattice readings continuous_dyadicAction)
open Precise (Config History posterior record)
open Variance (Tame)
variable {β s h p C D ε : ℝ} {k R : ℕ}
local notation "Λ" => DyadicTorus k
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

theorem estimate (hab : a ≠ b) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ Estimate hab β ε C := by
  obtain ⟨D,hD,hd⟩ := Precise.exists_independent hab hβ
  refine estimate_of_information hab hβ hε hD ?_
  intro k h s p R hs hs' hh hh' hp hp' hr hv hl
  exact hd k h s p (amp R) hs hs' hh hh' hp hp' hr hv _ (Record.coordinate_mem hab b)
    (Compare.continuous_coordinate b) hl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
