module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Choices

/-! Entries on supports meeting the complement vanish, including the separate lift of an isolated singleton. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration
open Cluster (cast_norm)
open Precision.Count (Connected)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H q : ℝ}
    {m : ℕ} {X U : Finset Site} {D : Finset (Finset Site)}

def labels (H : ℝ) (U : Finset Site) := U.powerset.filter (Connected H)

theorem mem_labels : X ∈ labels H U ↔ X ⊆ U ∧ Connected H X := by
  rw [labels,mem_filter,mem_powerset]

def Supported (q : ℝ) (U : Finset Site) (x : Bundle.Activity F u r) : Prop :=
  ∀ X, ¬ X ⊆ U → Bundle.view F u r (q^2) X x = 0

theorem Supported.home {x : Bundle.Activity F u r} (h : Supported q U x)
    {i : Site} (hi : i ∉ U) : x.1 i = 0 := by
  have hh := h {i} (fun hs => hi (singleton_subset_iff.mp hs))
  rw [Bundle.view_singleton,Bundle.singleton_apply] at hh
  simpa only [Bundle.home_move,Support.toSlot_single,map_zero] using congrArg (Bundle.home i) hh

theorem Supported.entry_zero {x : Bundle.Pair F u r} (h : Supported q U x.1)
    (hv : ∀ i, x.1.1 i = 0 → x.2 i = 0) (hX : ¬ X ⊆ U) :
    Acceleration.Cluster.entry F u r q m H D X x = 0 := by
  apply norm_eq_zero.mp
  by_cases hi : Register.Isolated m H D X
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hi.1
    rw [Acceleration.Cluster.entry,dite_eq_left hi,cast_norm]
    change ‖Support.toSingle r (x.2 (Register.anchor {i}))‖ = 0
    rw [Register.anchor_singleton,hv i (h.home (fun hi => hX (singleton_subset_iff.mpr hi))),
      map_zero,norm_zero]
  rw [Acceleration.Cluster.entry,dite_eq_right hi,cast_norm]
  change ‖Bundle.view F u r (q^2) X x.1‖ = 0
  rw [h _ hX,norm_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
