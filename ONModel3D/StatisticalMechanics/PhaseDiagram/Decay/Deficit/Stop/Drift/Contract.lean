module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Fee
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Read
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Climb
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Rank

/-! The matrix bounds exchanged between the low estimates and the controller of the
two-sided observations. Everything is taken at the common stopping time. See
positive/insert.md (2), (4), (8), (9) and positive/controller.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K}
  {s w : ℝ} {R : ℕ}

section


variable (S : Low.Stop T) (Q : ↥(slab s w R) → Ω → ℝ) (site : Fin K → ↥(slab s w R)) (m J : ℕ) (Λ : Insert.Scale ↥(slab s w R))

/-- Positive majorants of the live diagonal blocks. -/
def Majorants (p δ B C : ℝ) : Prop :=
  ∀ I : Mark R, ∃ D : Record K → Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ,
    (∀ ξ, (D ξ).PosSemidef) ∧
    (∀ ξ, ∀ j : Fin K, j.val < S.time ξ → Below (lift Report.final
      (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v (I.label s w)) Report.table j
      (T.pairTable Q j.val ξ)) (D ξ)) ∧
    One S.chance.tree p δ B C I (fun ξ => √(norm 4 (D ξ)))

/-- The stacked observation cost of a coefficient with the live indicator. -/
def stackFee (I I' : Mark R) (H : Fin K → Record K → Entry ↥(slab s w R) → Entry ↥(slab s w R) → ℝ)
    (ξ : Record K) : ℝ :=
  norm 4 (noiseMatrix (J := J) site m Λ.A Λ.L Λ.T Λ.height Λ.v (I.label s w) (I'.label s w)
    (fun j => if j.val < S.time ξ then H j ξ else 0))

/-- Provisional prices of the real heat coefficients. -/
def HeatBound (p δ B C : ℝ) : Prop :=
  ∀ I I' : Mark R, Two S.chance.tree p δ B C I I'
    (stackFee S site m J Λ I I' (T.heat Q))

/-- The noise after removing the upward derivative, in the units of the report noise. -/
def LowerBound (g : Fin K → Record K → ℝ) (p δ B ε : ℝ) : Prop :=
  ∀ I I' : Mark R, Two S.chance.tree p δ B ε I I'
    (stackFee S site m J Λ I I' (fun j ξ a b => T.heat Q j ξ a b -
      T.riseGain j ξ (g j ξ) * T.pairTable Q j.val ξ (Walk.prepend (site j) a) b))

/-- The block with endpoint weights, for any extension to natural times. -/
def driftBlock (I I' : Mark R) (F : ℕ → Record K → Entry ↥(slab s w R) → Entry ↥(slab s w R) → ℝ)
    (j : ℕ) (ξ : Record K) : Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ :=
  raise Report.final (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v (I.label s w))
    (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v (I'.label s w)) Report.table j (F j ξ)

/-- Entire and divided prefix bounds with the same cost. -/
def DriftBound (act : ℕ → Record K → Prop) (p δ B ε ζ C₀ : ℝ) : Prop :=
  ∀ F : ℕ → Record K → Entry ↥(slab s w R) → Entry ↥(slab s w R) → ℝ,
    (∀ j : Fin K, ∀ ξ, j.val < S.time ξ → F j ξ = T.rest Q (S.chance.noise j ξ) j ξ) →
    ∀ I I' : Mark R, ∃ f : Record K → ℝ, Two S.chance.tree p δ B ε I I' f ∧
      (∀ ξ, Row.Splits K (fun j => driftBlock site m J Λ I I' F j ξ) (· < S.time ξ) (f ξ)) ∧
      Cut.Divided S.chance.tree K ζ C₀ act (driftBlock site m J Λ I I' F) f

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
