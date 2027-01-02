module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Occupation.Alternating
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Occupation.Increment

/-! Measure the degree in the set of allowed extra sites while keeping every old graph fixed. Mixed differences are tested on the original signed table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {δ : ℝ}
    {U A : Finset Site} {D : Program F u r η θ B}
    {f : Table.Map (Fiber F u r V)}

open Scaling.Equator.Quiet.Level.Refined.Valuation (alternating alternating_insert alternating_congr)
variable {d n : ℕ} {P Q : Sheet F u r}

def Degree (d : ℕ) (P : Sheet F u r) : Prop :=
  ∀ X A : Finset Site, Disjoint X A → d < A.card → ∀ w : Fiber F u r X,
    alternating (fun S => slice P X S w) A = 0

theorem Degree.mono (h : Degree d P) (hn : d ≤ n) : Degree n P :=
  fun X A hx ha => h X A hx (hn.trans_lt ha)

theorem Degree.table (h : Degree d P) (hx : Disjoint X A) (ha : d < A.card) :
    ∑ S ∈ A.powerset, ((-1:ℝ)^(A.card-S.card)) • slice P X S = 0 := by
  refine Table.ext fun w => ?_
  change Table.eval w (∑ S ∈ A.powerset, ((-1:ℝ)^(A.card-S.card)) • slice P X S) =
    Table.eval w 0
  simp only [map_sum,map_smul,smul_eq_mul,Table.eval_apply,map_zero]
  exact h X A hx ha w

theorem Degree.linear (h : Degree d P) (hx : Disjoint X A) (ha : d < A.card)
    (v : Table.Map (Fiber F u r X) →L[ℝ] ℝ) :
    alternating (fun S => v (slice P X S)) A = 0 := by
  have he := congrArg v (h.table hx ha)
  simpa only [alternating,map_sum,map_smul,smul_eq_mul,map_zero] using he

theorem Degree.sub (h : Degree d P) (g : Degree d Q) : Degree d (P-Q) := by
  intro X A hx ha w
  have he (S : Finset Site) :
      slice (P-Q) X S w = slice P X S w - slice Q X S w := by
    change Table.eval w (slice (P-Q) X S) = _
    rw [slice,Pi.sub_apply,map_sub,map_sub]
    rfl
  simp only [he,alt_sub,h X A hx ha w,g X A hx ha w,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
