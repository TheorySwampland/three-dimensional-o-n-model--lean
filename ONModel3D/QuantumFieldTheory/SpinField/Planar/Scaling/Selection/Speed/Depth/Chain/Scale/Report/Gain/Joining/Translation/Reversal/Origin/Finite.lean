module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Measure

/-! The prescribed finite word has no nonzero input rows above the number of physical sites. This recovers the measured multilinear word as a convergent sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit.Action (Uses)
open Precision.Circuit
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a : Space F u r X} {b : Space F v r Y}
    {p q : Site → Space F (r/2) r {0}}
set_option maxHeartbeats 950000

variable (S : Start.Source F u r η E)
    (J : Site → A → E →L[ℝ] Space F (r/2) r {0})
    (W : Site → A → Space F (r/2) r {0}) (d : E)

open Shield.Frontier.Letter.Activation.Record (labelledSource)

variable (c : ↥X → A) {T : Table.Map (Fiber F u r X)}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥X => Space F (r/2) r {0}) ℝ}
    (U : Site → A → Space F (r/2) r {0})

theorem exhausted {t : ℝ} (hk : X.card < k) :
    labelledSource S d J U W t c k = 0 := by
  have hi : IsEmpty ↥(X.powersetCard k) :=
    ⟨fun z => hk.not_ge ((mem_powersetCard.mp z.property).2 ▸
      card_le_card (mem_powersetCard.mp z.property).1)⟩
  rw [labelledSource,polynomial,sum_of_isEmpty]
  rfl

theorem initial_sum (h : Displays η T O) {t : ℝ} (ht : t ≠ 0) :
    HasSum (fun k => t^k * N.eval _ (labelledSource S d J U W t c k)
      (N.pre Prod.snd measurable_snd T))
      (O (fun i => W i.val (c i) + augmented J U W t i.val (c i) (t,d))) := by
  rw [initial_read S J W d c U h ht]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  have he : X.card < k := Nat.not_lt.mp (mt mem_range.mpr hk)
  rw [exhausted S J W d c U he,map_zero,_root_.zero_apply,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
