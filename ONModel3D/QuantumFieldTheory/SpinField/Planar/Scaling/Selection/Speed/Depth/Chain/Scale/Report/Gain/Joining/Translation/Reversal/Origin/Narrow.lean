module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Assign

/-! The initial active radius may be smaller than the board radius. The passive letters retain their original microscopic positions. -/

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

open Precision.Circuit
open Precision.Circuit.Action (Atom Port Uses Input Rendered Sample)
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Layout)
open Slot (scale)
open Precision.Circuit.Exterior (act_one)

variable {H δ : ℝ} {m n ℓ : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u (scale F ℓ).val H δ m n)
    (l : Parent.Length F u (scale F ℓ).val δ)
    (hs : (scale F ℓ).val/2 < 1/2)

local notation "r₀" => Subtype.val (scale F ℓ)
local notation "v₀" => Subtype.val (scale F ℓ) * (1/2+δ)
set_option maxHeartbeats 1100000

variable {T : Finset Site} {A E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Start.Source F v (scale F ℓ).val η E)
    (J : Site → A → E →L[ℝ] Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (U : A → Slot.Mass F u) (x : ↥T → A)

theorem narrow_assignment (h : RoomFor (r₀) v ((r₀)*u) v X (T \ X) T)
    {k : ℕ} (hz : Z ⊆ X) (hk : Z.card = k) (e : Fin k → E) :
    Same η (assigned S J (placed g η U) (hz.trans h.fst) hk x e)
      (h.glue η (assigned S J (placed g η U) hz hk (subword h.fst x) e)
        (Precision.Raise.idle g η l.small l.lattice U (T \ X) (outsideWord sdiff_subset x))) := by
  have hu : (r₀)*u ≤ (r₀)/2 := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left g.small.le S.pos.le
  have hd : Disjoint X (T \ X) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  let a := (choice S J (subword (hz.trans h.fst) x)).chosen Z k hk e
  refine split_initial S.pos S.lower hu hz h hd a ?_
  have h₀ : (r₀)/2 ≤ (v₀) := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right l.slack.le) S.pos.le
  let P : Start.Source F (v₀) (r₀) η E := ⟨S.pos,h₀,S.small,S.protect,S.column⟩
  exact background_cut g l P U x (Board.ordinary_room g l h.fst h.snd hd) hz hu hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
