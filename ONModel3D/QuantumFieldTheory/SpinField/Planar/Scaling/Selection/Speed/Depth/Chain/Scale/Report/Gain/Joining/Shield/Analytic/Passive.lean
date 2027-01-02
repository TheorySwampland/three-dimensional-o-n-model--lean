module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Rest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Motion
import Mathlib.Tactic.Positivity

/-! Extend exactly the letters omitted by the active record. A common coefficient rate works for every finite set of sites, including the empty set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk

open Filter Finset Metric Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Scalar (Hull embed embed_norm)
open Acceleration.Support (Space Fiber)
open scoped Classical Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : ℝ → E} {s C K : ℝ}

set_option maxHeartbeats 1000000

open Translation.Reversal.Monomial (frozen Frozen unfilled unassigned place)
open Band (Motion)

variable {κ : Type} {F : Frame κ} {r v : ℝ} {V : Finset Site}
    {L : ℝ} {p : ℕ}
    {y₀ : ℝ → ∀ i : ↥V, Space F v r {i.val}}
    (hy : ∀ i, Nonempty (Motion K L (fun t => y₀ t i)))

include hy in
theorem passive (hK : 1 ≤ K) (hs : s*K ≤ 1/2)
    (hp : V.card ≤ p) (J : Finset ↥V) :
    Admits s ((4*K)^p) (fun t => frozen (unfilled J (y₀ t))) := by
  let U := unassigned V J
  let a₀ := fun i : Fin U.card =>
    Acceleration.Support.unit F v r {(U.equivFin.symm i).val}
  let f := fun t (i : Fin U.card) => unfilled J (y₀ t) (U.equivFin.symm i)
  have ha (i : Fin U.card) : Admits s (2*K) (fun t => f t i) := by
    obtain ⟨m⟩ := hy (place V J (U.equivFin.symm i))
    exact Admits.germ m.original hs
  refine (Admits.tensor a₀ (f := f) ha).mono le_rfl ?_
  rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hK)
    ((card_le_card (show U ⊆ V from sdiff_subset)).trans hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk
end
