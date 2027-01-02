module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Activity

/-! Pay for each selected input exactly once. Reading the polynomial against a symmetric original observation recovers its entire multilinear expansion before any insertion. -/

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

def Displays (η : Wide) (T : Table.Map (Fiber F u r X))
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥X => Space F (r/2) r {0}) ℝ) : Prop :=
  ∀ p a, Arranged η p a → N.eval _ a T = O (fun i => p i.val)

theorem selected (h : Displays η T O) (Z : ↥(X.powersetCard k)) :
    N.eval _ (assigned S J W (mem_powersetCard.mp Z.property).1 (mem_powersetCard.mp Z.property).2 c
      (fun _ => d)) T =
    O (fun i => if i.val ∈ Z.val then J i.val (c i) d else W i.val (c i)) := by
  let z : Site → Space F (r/2) r {0} := fun i =>
    if hi : i ∈ X then
      if i ∈ Z.val then J i (c ⟨i,hi⟩) d else W i (c ⟨i,hi⟩) else 0
  have hv (i : ↥X) : (if i.val ∈ Z.val then J i.val (c i) d else W i.val (c i)) =
      z i.val := by
    dsimp only [z]
    rw [dite_eq_left i.property]
  exact (h z _ (Arranged.assigned S J W d c _ _ hv)).trans (congrArg O (funext hv).symm)

theorem measured (h : Displays η T O) (k : ℕ) :
    N.eval _ (polynomial S J W c k (fun _ => d)) (N.pre Prod.snd measurable_snd T) =
      ∑ Z ∈ X.powersetCard k,
        O (fun i => if i.val ∈ Z then J i.val (c i) d else W i.val (c i)) := by
  rw [polynomial,_root_.sum_apply,map_sum,_root_.sum_apply]
  refine Eq.trans ?_ (sum_attach (X.powersetCard k)
    (fun Z => O (fun i => if i.val ∈ Z then J i.val (c i) d else W i.val (c i))))
  refine sum_congr rfl fun Z _ => ?_
  change N.eval _ (Precision.Seed.stamp F u r X Z.val (assigned S J W (mem_powersetCard.mp Z.property).1
    (mem_powersetCard.mp Z.property).2 c (fun _ => d))) (N.pre Prod.snd measurable_snd T) = _
  rw [Precision.Seed.stamp,N.eval_reindex]
  refine Eq.trans ?_ (selected S J W d c h Z)
  refine congrArg (N.eval _ _) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pre_apply]

theorem expansion (h : Displays η T O) (t : ℝ) :
    O (fun i => W i.val (c i) + t • J i.val (c i) d) =
      ∑ k ∈ range (X.card+1), t^k *
        N.eval _ (polynomial S J W c k (fun _ => d)) (N.pre Prod.snd measurable_snd T) := by
  rw [expand O t (fun i => J i.val (c i) d) (fun i => W i.val (c i)),sum_powerset]
  refine sum_congr rfl fun k _ => ?_
  rw [measured S J W d c h,mul_sum]
  exact sum_congr rfl fun Z hZ => by rw [(mem_powersetCard.mp hZ).2]

theorem initial_read (U : Site → A → Space F (r/2) r {0})
    (h : Displays η T O) {t : ℝ} (ht : t ≠ 0) :
    O (fun i => W i.val (c i) + augmented J U W t i.val (c i) (t,d)) =
      ∑ k ∈ range (X.card+1), t^k *
        N.eval _ (labelledSource S d J U W t c k) (N.pre Prod.snd measurable_snd T) := by
  have he : t • ((1,t⁻¹ • d) : ℝ × E) = (t,d) := Prod.ext (mul_one _) (smul_inv_smul₀ ht d)
  have hh := expansion (augment S) (augmented J U W t) W (1,t⁻¹ • d) c h t
  simp only [← map_smul,he] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
