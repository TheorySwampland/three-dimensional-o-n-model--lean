module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Move

/-! Propagate restriction across all signed derivative orders on a common fine schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

variable {U : Type} [MeasurableSpace U] {Y Z : Finset Site} {C : ℝ}
    (E : Record F U η θ C Z) (sites : W → Finset Site) (whereAt : U → Finset Site)
    (φ : U → W)

namespace Scope

open Precision.Shuffle (advance splitAt)
variable {D E sites whereAt φ} (s : Scope D E sites whereAt φ Y)
    {x : ℕ → N W} {y : ℕ → N U}

private theorem insert_eq (D : Record F W η θ B X) (hx : X.card ≤ n) (hk : k < n) (i : ℕ) :
    (D.operation n).insert k i = (D.channel hx hk i).push := by
  simp only [operation,dite_eq_left (hk.trans_le (le_max_left n X.card))]
  exact (show ∀ m (h : X.card ≤ m) (h' : k < m), m = n →
    (D.channel h h' i).push = (D.channel hx hk i).push from
    fun m _ _ e => by subst m; rfl) _ _ _ (max_eq_left hx)

theorem history (h : ∀ l, Equivalent sites Y φ s.measurable (x l) (y l))
    (hx : X.card ≤ n) (hz : Z.card ≤ n) (hk : k ≤ n) (l j : ℕ) :
    Equivalent sites Y φ s.measurable (D.history x n l k j) (E.history y n l k j) := by
  induction k generalizing j with
  | zero =>
    simp only [Record.history]
    split
    · exact h l
    exact Equivalent.zero
  | succ k ih =>
    rw [Record.history,Record.history,advance,advance,splitAt,splitAt]
    refine Equivalent.add (Equivalent.smul ?_ _) (Equivalent.sum fun i _ => ?_)
    · change Equivalent sites Y φ _ (D.pass (max n X.card) _) (E.pass (max n Z.card) _)
      rw [max_eq_left hx,max_eq_left hz]
      exact s.pass (ih (Nat.le_of_succ_le hk) _) n
    rw [insert_eq D hx hk,insert_eq E hz hk]
    exact s.channel (ih (Nat.le_of_succ_le hk) _) hx hz hk i

private theorem exit_eq (D : Record F W η θ B X) (hx : X.card ≤ n) (k : ℕ) (μ : N W) :
    D.exit n k μ = D.lower (width_lower D.room n k) μ := by
  have e : D.level n k = Acceleration.Start.width D.room n k := by rw [level,max_eq_left hx]
  exact (show ∀ a : Wide, ∀ h : η.val ≤ a.val, a = Acceleration.Start.width D.room n k →
    D.lower h μ = D.lower (width_lower D.room n k) μ from
    fun a _ ha => by subst a; rfl) _ _ e

theorem term (h : ∀ l, Equivalent sites Y φ s.measurable (x l) (y l))
    (hd : D.closed) (he : E.closed) (l : ℕ) (hk : k ≤ m) (j : ℕ) :
    Equivalent sites Y φ s.measurable
      (D.exit m k (D.history x m l k j)) (E.exit m k (E.history y m l k j)) := by
  let p := m+X.card+Z.card
  have hm : m ≤ p := by unfold p; omega
  have hx : X.card ≤ p := by unfold p; omega
  have hz : Z.card ≤ p := by unfold p; omega
  rw [← D.exit_history x hd hm hk,← E.exit_history y he hm hk,exit_eq D hx,exit_eq E hz]
  exact s.lower (s.history h hx hz (hk.trans hm) l j) _

end Scope

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
