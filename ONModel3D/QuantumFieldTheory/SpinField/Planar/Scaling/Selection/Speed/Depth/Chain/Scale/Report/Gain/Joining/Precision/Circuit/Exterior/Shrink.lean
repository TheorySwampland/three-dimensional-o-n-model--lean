module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Isolated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Replace

/-! Use the calibrated isolated lift before filling the rest of a physical marked packet. -/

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

def shrunk (k : ℕ) (x : Bundle.Pair F u r) : Bundle.Pair F u r :=
  (x.1,Bundle.repeatAlong id (shrink h k) x.1.1)

variable {T : Space F (r*(1/2+δ)) r (Draw.output m w) →L[ℝ] ℝ}
    (ht : Reading η o O T) (hO : Separation F (r*(1/2+δ)) r (Draw.output m w) O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

include ht hO hi in
theorem read_shrunk (q : ℝ) (x : Bundle.Pair F u r)
    (ha : ∀ z, Parent.Aligned h o k x z) :
    T (part g η q x hc rfl) = T (part g η q (shrunk h k x) hc rfl) := by
  let L := Draw.placement g hc.1 w
  let M := L.product η h.fit.one h.upper
  let A (z : Bundle.Pair F u r) := fun j =>
    Cluster.entry F u r q m H D (site hc.1 j) z
  refine Chart.replace_all (T.compContinuousMultilinearMap M) (A x) (A (shrunk h k x)) ?_
  intro y i
  by_cases h₁ : Isolated m H D (site hc.1 i)
  · change T (M (Function.update y i (A x i))) = T (M (Function.update y i (A _ i)))
    simp only [A,isolated_entry h₁]
    exact switch L i h ht hO hi (open_at g h hc i h₁) (source_one h₁) _ _
      (fun W hw => (ha _ W hw).symm) y
  have he : A x i = A (shrunk h k x) i := by
    simp only [A,Cluster.entry,dite_eq_right h₁]
    exact Cluster.cast_same _ _ rfl
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
