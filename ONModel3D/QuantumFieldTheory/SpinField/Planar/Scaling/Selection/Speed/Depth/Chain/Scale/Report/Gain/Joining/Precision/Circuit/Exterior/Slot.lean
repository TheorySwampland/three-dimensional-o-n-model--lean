module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Reading

/-! One isolated support has exactly the physical magnetic probe of the omitted family. -/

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
open Function (update update_of_ne update_self)
open QFTInfra.Foundation (Point)
variable {n : ℕ} {P : Fin n → Finset Site}
    (L : Layout F u v r s P Y) (x : ∀ i, Fiber F u r (P i)) (i : Fin n)

def atom (e : X = {0}) (w : Slot.Local F u) : Fiber F u r X :=
  ⟨w.val,by rw [e]; exact Support.origin.mpr w.property⟩

theorem measurable_atom (e : X = {0}) :
    Measurable (atom (F := F) (u := u) (r := r) e) :=
  measurable_subtypeVal.subtype_mk

def input (r : ℝ) (e : X = {0}) : Mass F u →L[ℝ] Space F u r X :=
  N.reindex (atom e) (measurable_atom e)

theorem input_point (e : X = {0}) (a : Slot.Local F u) :
    input r e (Slot.point η a) = Support.point η (atom e a) := by
  rw [input,Slot.point,map_smul,N.reindex_dirac]
  rfl

variable (h : Room F u η γ) (hv : v < 1/2) {T : Space F v s Y →L[ℝ] ℝ}
    (ht : Reading η o O T) (hO : Separation F v s Y O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

include ht hO hi in
theorem one (ho : Open L i) (he : P i = {0}) (b : Mass F u) :
    T (L.product η h.fit.one h.upper
      (update (fun j => Support.point η (x j)) i (input r he b))) =
      probe h o (socket L x i O) b := by
  have h₀ := Turn.tested_slot L η h.fit.one h.upper ht.tested
    (fun j => Support.point η (x j)) i
  have h₁ := Turn.tested_reindex (atom (r := r) he) (measurable_atom _) h₀
  have h₂ : Tested (probe h o (socket L x i O)) := ⟨_,fun _ => rfl⟩
  refine congrFun (h₁.ext_point η h₂ ?_) b
  intro w
  have hu : update (fun j => Support.point η (x j)) i (Support.point η (atom he w)) =
      fun j => Support.point η (update x i (atom he w) j) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    simp [hj]
  change T (L.product η h.fit.one h.upper
    (update (fun j => Support.point η (x j)) i (input r he (Slot.point η w)))) = _
  rw [input_point,hu,L.product_point,ht.point,probe,Slot.pairing_point,F.put_slice]
  have hh := Symmetry.Cube.Cover.of_remote (socket_remote L x i h.fit.one hO ho) h.upper
  exact (hi (frame L i) _ _ (hh.join h.fit.one w) (hO.join h.fit.one _)
    (socket_nodes L x i O (atom he w))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
