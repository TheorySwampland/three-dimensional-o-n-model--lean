module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Footprint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Single

/-! Pull the moving test back to the actual cells carrying the prescribed letters before passage to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow
open Acceleration.Support (Fiber)
open Acceleration.Start (Source drop includeCell drop_include)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

namespace Far

variable {κ V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Frame κ} {u r : ℝ} {θ a : Wide} {R X : Finset Site}
    (S : Source G u r θ V)
    (U : Site → A → Acceleration.Support.Space G (r/2) r {0})
    (p : ↥R → A) (ha : a.val < θ.val)


def letters :=
  drop G (r/2) r R ha.le (Precision.Seed.background S U (Precision.Seed.rest R) p)

def place (hR : R ⊆ X) (w : Fiber G (r/2) r R) : Fiber G u r X :=
  ⟨w.val,w.property.enlarge S.lower hR⟩

def narrow (R : Finset Site) (f : Table.Map (Fiber G u r X)) :
    Table.Map (Fiber G (r/2) r R) :=
  if h : R ⊆ X then N.pre (place S h) measurable_subtypeVal.subtype_mk f else 0

theorem narrow_apply (f : Table.Map (Fiber G u r X)) (h : R ⊆ X)
    (w : Fiber G (r/2) r R) : narrow S R f w = f (place S h w) := by
  rw [narrow,dite_eq_left h]
  exact N.pre_apply _ _ f w

theorem letters_read (f : Table.Map (Fiber G u r X)) (h : R ⊆ X) :
    N.eval _ (letters S U p ha) (narrow S R f) =
      N.eval _ (fixedGraph S U h p ha) f := by
  rw [fixedGraph,drop_include,includeCell,N.eval_reindex,narrow,dite_eq_left h]
  rfl

theorem letters_bound {f : Table.Map (Fiber G u r X)} (h : R ⊆ X)
    {K : ℝ} (hK : 0 ≤ K) (hf : ∀ w, ‖f (place S h w)‖ ≤ K) :
    ‖N.eval _ (fixedGraph S U h p ha) f‖ ≤ ‖letters S U p ha‖ * K := by
  rw [← letters_read]
  refine (N.norm_pair _ _).trans (mul_le_mul_of_nonneg_left
    ((Table.norm_le hK).mpr ?_) (norm_nonneg _))
  intro w
  rw [narrow_apply S f h w]
  exact hf w

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
