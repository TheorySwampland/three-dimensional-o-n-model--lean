module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cover
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Current

/-! Use the common pair majorants for the bounded column, with the stronger radius and the
same dyadic marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V]
  {Λ : Scale V} {u : ℝ}

variable {s w p δ b C : ℝ} {R : ℕ}

namespace Column

variable (B : Column S V)

omit [DecidableEq V] [Fintype V] in
theorem input_symmetric (ξ : Record K) (k : Fin K) : Lift.Symmetric (B.input ξ k) := by
  intro r π z c
  simp only [input,T.single_perm]

omit [DecidableEq V] [Fintype V] in
theorem input_known (k : Fin K) :
    S.chance.tree.Known k.val fun ξ => B.input ξ k := by
  intro ξ η he
  funext a c
  simp only [input,S.known _ ξ η he,T.known_single B.Q B.F k.val ξ η he]

theorem current_change (Λ : Scale V) (hu : 0 < u) (I : Option (Set V)) (ξ : Record K)
    (k : Fin K) :
    B.current m J (atRadius Λ hu) I ξ k =
      diagonal (factor Λ u) * B.current m J Λ I ξ k := by
  ext a c
  refine Eq.trans ?_ (Matrix.diagonal_mul (factor Λ u) (B.current m J Λ I ξ k) a c).symm
  change (if k.val < Report.final a then weight B.site m J (atRadius Λ hu) I a *
    B.input ξ k (Report.table a) c else 0) =
    factor Λ u a * (if k.val < Report.final a then weight B.site m J Λ I a *
      B.input ξ k (Report.table a) c else 0)
  rw [radius_weight Λ hu]
  split_ifs <;> ring

theorem enlarge (hu : 0 < u) (hv : Λ.v ≤ u) (I : Option (Set V)) (ξ : Record K) {z : ℝ}
    (h : Lift.Cover (B.current m J Λ I ξ) z) :
    Lift.Cover (B.current m J (atRadius Λ hu) I ξ) z := by
  rw [show B.current m J (atRadius Λ hu) I ξ = _ from funext (B.current_change Λ hu I ξ)]
  exact h.left (Cap.diagonal_le fun a => by
    rw [abs_of_nonneg (factor_le Λ hv a).1]
    exact (factor_le Λ hv a).2)

end Column

open Joint (Mark)
variable {Λ' : Scale ↥(slab s w R)} (B : Column S ↥(slab s w R))

theorem common (hu : 0 < u) (hv : Λ'.v ≤ u)
    (h : Joint.Majorants S B.Q B.site m J Λ' p δ b C) :
    ∃ z : Mark R → Record K → ℝ,
      (∀ U, Joint.One S.chance.tree p δ b C U (z U)) ∧
      ∀ U : Mark R, ∀ ξ, Lift.Cover (B.current m J (atRadius Λ' hu) (U.label s w) ξ) (z U ξ) := by
  choose D hD hl hz using h
  exact ⟨fun U ξ => √(norm 4 (D U ξ)),hz,fun U ξ =>
    B.enlarge hu hv _ ξ (B.covered _ ξ (hD U ξ) (hl U ξ))⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
