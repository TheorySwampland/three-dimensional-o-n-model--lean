module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Confinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Coefficient

/-! Each individual delayed history stays in its domain. On that domain the terminal mask can be removed before performing any summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (drop drop_point)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal
open Joining.Translation.Reversal.Direct.Stack (Symmetric)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a : Wide} {n i j k l : ℕ} {h : RoomFor r u v u X Y V}
    {D : Bare F u r X η θ B} {E : Bare F u r V η θ C}
    {P : ℕ → N (Mark F u r X)} {Q : ℕ → N (Mark F u r V)} {S : Space F v r Y}
    (ha : η.val < a.val) (hb : a.val < θ.val)

set_option maxHeartbeats 1000000

open Acceleration.Start (Source)
open Precision.Shuffle (splitAt sign)
variable {A J₀ : Type} [NormedAddCommGroup J₀] [NormedSpace ℝ J₀]
    (L : Source F u r θ J₀) (d₀ : J₀)
    (J : Site → A → J₀ →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0})
    (t : ℝ) (w : ↥X → A)

local notation "P₁" => labelledSource L d₀ J U W t w

theorem inner_mask (D : Bare F u r X η θ B) (l k i : ℕ) (f : Table.Map (Fiber F u r X)) :
    N.eval _ (endpoint (tighten (marked D) ha hb) (P₁) l k i) (mask X f) =
      N.eval _ (endpoint (tighten (marked D) ha hb) (P₁) l k i) (N.pre Prod.snd measurable_snd f) := by
  have hh := (tighten (marked D) ha hb).history_grade (P₁) ((guarded (gauge D ha hb) (l+k)).operation_local k)
    (source_inside L d₀ J U W t w (l+k) l) k i
  have he : endpoint (tighten (marked D) ha hb) (P₁) l k i ∈ grade (outsideGrade (l+k)) (0+l+k) :=
    (tighten (marked D) ha hb).lower_grade _ hh
  rw [← sub_eq_zero,← map_sub]
  refine he _ fun z hz => ?_
  have hs : z.1 ⊆ X := by
    by_contra hn
    rw [outsideGrade,ite_eq_right hn] at hz
    omega
  rw [← Table.eval_apply,map_sub,Table.eval_apply,Table.eval_apply,mask_apply,
    stamp,ite_eq_left hs,one_mul,N.pre_apply,sub_self]

theorem narrow_cost (D : Bare F u r X η θ B)
    {f g : Reading (Mark F u r X)}
    (he : ∀ l k i q, N.eval _ (endpoint (tighten (marked D) ha hb) (P₁) l k i) (f a q) =
      N.eval _ (endpoint (tighten (marked D) ha hb) (P₁) l k i) (g a q)) (m : ℕ) :
    remainder (tighten (marked D) ha hb) f (P₁) t m = remainder (tighten (marked D) ha hb) g (P₁) t m := by
  cases m with
  | zero => rfl
  | succ m => simp only [remainder,partRead,splitAt,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
