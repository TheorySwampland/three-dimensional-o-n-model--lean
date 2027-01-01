module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Shrink

/-! Feed each original narrowed input into the same layout as the isolated lift, using the exact unmarked sum. -/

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
variable (k : ℕ) (D : Finset (Finset Site))

theorem source_many (hi : ¬ Isolated m H D X) : source m H D X = X :=
  ite_eq_right hi

def relocate (X : Finset Site) : Space F (v₀) r X →L[ℝ] Space F u r (source m H D X) :=
  if hi : Isolated m H D X then
    (input r (source_one hi)).comp ((shrink h k).comp
      ((Bundle.home (anchor X)).comp (Start.includeCell F r g.room (anchored hi).subset)))
  else Start.includeCell F r g.room (source_many D hi).symm.subset

set_option maxHeartbeats 1200000 in
theorem relocate_tested {T : Space F u r (source m H D X) →L[ℝ] ℝ} (ht : Tested T) :
    Tested (T.comp (relocate g h k D X)) := by
  by_cases hi : Isolated m H D X
  · rw [relocate,dite_eq_left hi]
    have hs := Turn.tested_reindex (atom (r := r) (source_one hi)) (measurable_atom _) ht
    have hu : Tested ((T.comp (input r (source_one hi))).comp (shrink h k)) := by
      obtain ⟨p,hp⟩ := hs
      obtain ⟨q,hq⟩ := Initial.Window.shrink_tested h k p
      exact ⟨q,fun v => (hp _).trans (hq v)⟩
    have hh := Turn.tested_reindex (Bundle.recenter (F := F) (u := u) (r := r) (anchor X))
      (Bundle.measurable_recenter _) hu
    exact Turn.tested_reindex _ _ hh
  rw [relocate,dite_eq_right hi]
  exact Turn.tested_reindex _ _ ht

theorem relocate_eq (x : Bundle.Pair F u r) (q : ℝ) (b : Space F (v₀) r X)
    (hb : Bundle.extend F r g.room X b = Bundle.view F u r (q^2) X x.1) :
    relocate g h k D X b = Cluster.entry F u r q m H D X (shrunk h k x) := by
  by_cases hi : Isolated m H D X
  · have aux {z : Site} (he : X = {z}) :
        Bundle.home z (Start.includeCell F r g.room he.subset b) = x.1.1 z := by
      subst X
      rw [← Parent.home_label x z (q^2),← hb]
      rfl
    rw [relocate,dite_eq_left hi,isolated_entry hi]
    simp only [ContinuousLinearMap.comp_apply,aux (anchored hi)]
    rfl
  have aux {Y : Finset Site} (he : X = Y) :
      Start.includeCell F r g.room he.subset b =
        Cluster.castMap he ((Bundle.view F u r (q^2) X).comp
          (ContinuousLinearMap.fst ℝ _ _)) (shrunk h k x) := by
    subst Y
    exact hb
  rw [relocate,dite_eq_right hi,Cluster.entry,dite_eq_right hi]
  exact aux _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
