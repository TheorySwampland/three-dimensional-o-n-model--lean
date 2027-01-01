module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Narrow

/-! The physical empty coefficient at order one vanishes on every finite chart. The entire empty reading is exact on a chart with no available cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Network.Volume (Space)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {r u c b : ℝ}
    {E : Set (Flow.Family × Space)}

open Acceleration.Start.Transfer.RealArc (Stage column matrix sampled)
open Acceleration.Start.Transfer

variable {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ}

local notation "V₀" => Acceleration.Start.Contact.raw F o η x

open Acceleration.Start.Transfer.RealArc (Rates)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)

variable {K M : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C : Rates}
    (A : Seam.Full e S hK hc v u r C M 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val)

open Route
open scoped NNReal

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (R : Decision I) {C₁ : ℝ} {τ : ℝ≥0} (J : Z → I → Input G T u r b η C₁ τ 0)
    (hC : 1 ≤ C₁) (hτ : 0 < τ)
    (hf : 1 ≤ G.protect) (hu : u ≤ 1) (X : Finset Site)

local notation "D₀" => Trace.body A h hs hb hw R J hC hτ X
local notation "T₀" => unmarked hf hu r X I Z η g y
local notation "K₀" => Acceleration.Start.Transfer.amount c

variable [IsEmpty I] (ha : η.val < a.val) (ha' : a.val < θ.val)
    {β : Wide} (hβ : a.val ≤ β.val) (hβ' : β.val ≤ θ.val)

include ha ha' hβ hβ' in
theorem first_zero (z : Z) :
    N.eval _ (vacuum β (Route.Body.initial I z G u r X)) ((D₀).signal (T₀ η 0) β 1) = 0 := by
  let w := Route.Body.initial I z G u r X
  have hη := ha.le.trans hβ
  have hs₀ := signal_initial (D₀) (T₀ η 0) hη
    (T := T₀) (fun w => sample_initial hf hu X β hη w e)
  have hm := ((D₀).record.generated ha ha' _ (D₀).natural
    ((D₀).record.seed_matches (T₀ η 0))).2 β hβ hβ' 0 w
  change (∑ i ∈ range (0+1), N.eval _ ((D₀).record.run β i w)
    ((D₀).signal (T₀ η 0) β (0-i))) = ((0+1:ℕ):ℝ) * (D₀).signal (T₀ η 0) β (0+1) w at hm
  simp only [zero_add,range_one,sum_singleton,tsub_zero,Nat.cast_one,one_mul,hs₀] at hm
  have he := ((bare_answers A h hs hb hw R J hC hτ hf hu X hη w).self_of_nhds).tsum_eq
  rw [tsum_eq_single 0,pow_zero,one_mul,add_zero] at he
  · have hr := response_vacant e S v b u r X (R.cell w.1.seen none) 0 β
    change Seam.Full.response e S v b (R.cell w.1.seen none) 0 β w.2 (fun _ => V₀ 0) = 0 at hr
    dsimp only at he
    rw [hr,mul_zero,hm] at he
    rw [vacuum,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul]
    exact (congrArg (· * (D₀).signal (T₀ η 0) β 1 w) (price_empty G β.val)).symm.trans he
  intro i hi
  rw [zero_pow hi,zero_mul]

include ha ha' hβ hβ' in
theorem empty_unit (z : Z) (t : ℝ) :
    series ((Trace.body A h hs hb hw R J hC hτ ∅).signal
      (unmarked hf hu r ∅ I Z η g y η 0)) β
      (vacuum β (Route.Body.initial I z G u r ∅)) t = 1 := by
  refine unmarked_unit A h hs hb hw R J hC hτ hf hu ∅ ha ha' ?_ hβ hβ' z t
  refine unmarked_motion A h hs hb hw R J hC hτ hf hu ∅ ha ha' ?_
  intro β _ _ w hp
  obtain ⟨i,hi,_⟩ := w.2.property.2.2 ⟨0,hp⟩
  exact (notMem_empty _ hi).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
