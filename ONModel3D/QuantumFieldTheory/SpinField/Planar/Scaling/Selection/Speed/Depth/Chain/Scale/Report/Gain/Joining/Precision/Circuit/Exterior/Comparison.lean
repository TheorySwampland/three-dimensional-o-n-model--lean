module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Merge

/-! Compare both physical products first on all atoms and then on the original signed measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Register (Packet Isolated fine width_real position source zoom anchor)
open Turn
open Cluster (Scheme site)
open Initial.Window (shrink reduced)

variable {H δ q : ℝ} {a m k : ℕ} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (h : Room F u η γ)
    {w : Draw.Mark D} (hc : Draw.Cluster m H w)

local notation "v₀" => r*(1/2+δ)
open Report (vacuum tile)
open Raise (occupied mix attach Covered)
variable {B : Finset Site} (ht : 1/2+δ+u ≤ 1) (hd : Disjoint (Register.support D) B)
    (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)
    (hy : Fits m u r δ Y D) (hb : Covered m Y B)
open Function (update update_of_ne update_self)
variable (k : ℕ)
    {T : Space F (r*(1/2+δ)) r (Draw.output m w) →L[ℝ] ℝ}
    (hT : Reading η o O T)
    (hO : Separation F (r*(1/2+δ)) r (Draw.output m w) O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hw : (width m:ℝ) = F.ratio.val^(a+k))

local notation "X₀" => Cluster.site (And.left hc)
local notation "Y₀" => Draw.output m w
local notation "L₀" => Draw.placement g (And.left hc) w
local notation "B₀" => places g (And.left hc) (Finset.Subset.refl _) w

set_option maxHeartbeats 900000

include hT in
theorem separate_relocated :
    Separate (fun b : ∀ i, Space F (v₀) r (X₀ i) =>
      T ((L₀).product η g.protect g.small (fun i => relocate g h k D (X₀ i) (b i)))) := by
  intro b i
  let x := fun i => relocate g h k D (X₀ i) (b i)
  have hh := relocate_tested g h k D (Turn.tested_slot L₀ η g.protect g.small hT.tested x i)
  have he (z) : (fun j => relocate g h k D (X₀ j) (update b i z j)) =
      update x i (relocate g h k D (X₀ i) z) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    simp [x,hj]
  obtain ⟨p,hp⟩ := hh
  refine ⟨p,fun z => ?_⟩
  exact (congrArg (fun t => T ((L₀).product η g.protect g.small t)) (he z)).trans (hp z)

include hT hO hi hw in
theorem compare (hb : Covered m (Y₀) B)
    (b : ∀ i, Space F (v₀) r (X₀ i)) :
    T ((L₀).product η g.protect g.small (fun i => relocate g h k D (X₀ i) (b i))) =
      T (fill g ht hd hr hp B₀ hb η
        ((occupied g hc.1).product η g.protect (g.room.trans_lt g.small) b)) := by
  have ha := separate_relocated g h hc k hT
  have hz := product_separate (occupied g hc.1) g.protect (g.room.trans_lt g.small)
    (tested_fill g ht hd hr hp B₀ hb hT.tested η) η
  refine congrFun (ha.agree η hz fun x => ?_) b
  simp only [ContinuousLinearMap.comp_apply,relocate_point,Layout.product_point,fill_point]
  refine hT.permute g.protect hi hO _ _ ?_
  rw [packed_nodes,merge_nodes g h hc k hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
