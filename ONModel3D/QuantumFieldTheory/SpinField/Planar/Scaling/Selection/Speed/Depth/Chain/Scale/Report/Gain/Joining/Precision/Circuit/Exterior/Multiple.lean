module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Uncolored

/-! The unmarked term in each marked component agrees exactly with the sum of its raw letter configurations. -/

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

open Packing (Grid)
open Raise (Tracks child_free child_cover)
variable {A : Type} [Fintype A] {S : Finset (Finset Site)} {α : ℝ}
    (d : Parent.Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)
    (x : Bundle.Pair F u r)

include hT hO hi hw in
theorem multiple (J : Finset (Grid m)) (h₀ : 1/2+δ+u ≤ 1)
    (h₁ : r ≤ 1) (h₂ : ∃ p : ℤ, r = F.period^p)
    (hu : ∑ a, U a = vacuum F u η) (hx : Tracks g d x S q α)
    (ha : ∀ z, Parent.Aligned h o k x z) (hs : D ⊆ S) :
    T (part g η q x hc rfl) = T (uncolored g η J h₀ h₁ h₂ d U hc rfl) := by
  let b := fun i => ∑ c, d (X₀ i) c
  have he : (fun i => Cluster.entry F u r q m H D (X₀ i) (shrunk h k x)) =
      fun i => relocate g h k D (X₀ i) (b i) :=
    funext fun i => (relocate_eq g h k D x q (b i) (hx.sum _ (hs (hc.1.enumerate i).property))).symm
  refine (read_shrunk g h hc hT hO hi q x ha).trans ?_
  change T ((L₀).product η g.protect g.small _) =
    T (∑ c, raw g η hc.1 h₀ (child_free J (Y₀) D) h₁ h₂ B₀ (child_cover J _ _) d U c)
  rw [he,raw_total,Raise.active_total,vacant_total g h₁ h₂ U _ hu]
  exact compare g h hc h₀ (child_free J (Y₀) D) h₁ h₂ k hT hO hi hw
    (child_cover J _ _) b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
