module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Mixed.Local
import Mathlib.Tactic.Linarith

/-! For each leg compare its predicted and original values in the presence of a disjoint product of the other histories. Only moments of the paired groups are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Lag.Puncture
open Lag.Puncture.Condition (Strong Moderate)
open Lag.Translate (Tracks)
open Exchange.Lift (view)
open scoped Classical Topology

variable {A : Type} {S : Finset Site} {a : Site} {D V : Set Site}
    {Y Z : (↥S → A) → Direction} {k : ℕ} {L : ℝ}

open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)

variable [Fintype A] {Q : Model (↥S → A)}
    {Y' Z' : (↥S → A) → Direction} {W : Set Site} {M : ℝ}

structure Replacement (Q : Model (↥S → A)) (k : ℕ) (M : ℝ) (D V : Set Site)
    (Y Z : (↥S → A) → Direction) : Prop where
  outside : Local D Y
  point : Local D Z
  test : ∀ O : (↥S → A) → Direction, Local (V ∩ Dᶜ) O →
    Moderate Q k M O → Moderate Q k M (O*Y) → Moderate Q k M (O*Z) →
    testNorm k 1 (Q.law (O*Y) - Q.law (O*Z)) ≤ 3 * M⁻¹

def Replaces (Q : Model (↥S → A)) (k : ℕ) (M : ℝ) (D : Set Site)
    (Y Z : (↥S → A) → Direction) : Prop :=
  ∀ O : (↥S → A) → Direction, Local Dᶜ O → Moderate Q k M O →
    testNorm k 1 (Q.law (O*Y) - Q.law (O*Z)) ≤ M⁻¹

theorem Replaces.here (h : Replaces Q k M D Y Z) (hm : 0 ≤ M)
    (hf : Local D Y) (hg : Local D Z) : Replacement Q k M D V Y Z := by
  refine ⟨hf,hg,fun O ho hb _ _ => ?_⟩
  exact (h O (widen ho Set.inter_subset_right) hb).trans
    (le_mul_of_one_le_left (inv_nonneg.mpr hm) (by norm_num))

variable [Nonempty A]

theorem replaces {I : Type} [Fintype I] {T : Kernel (↥S → A) I}
    (ht : Condition.Test Q T W V k M) (hD : Dᶜ ⊆ V) (hx : Local W Y)
    (hy : Strong Q k M Y) :
    Replaces Q k M D (report T (Condition.forecast Q T Y)) Y := by
  intro O hO hm
  rw [Condition.plain,map_neg_eq_map]
  exact ht.apply hx (widen hO hD) (hy.moderate ht.one) hm (Or.inl rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed
end
