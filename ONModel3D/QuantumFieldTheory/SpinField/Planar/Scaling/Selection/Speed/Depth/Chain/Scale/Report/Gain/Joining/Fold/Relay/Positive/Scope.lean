module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control

/-! The calibration, the common outer ring and each one-step
letter have the required joint observations on the same bottom law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Reference TreeJet Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox)
open scoped Classical

variable {A I J X : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j d D k B s : ℕ} {p y : Site}
    {K : Channel (width m) A} {W : Finset Site}
    {U : ℤ → Expansion ℕ A X} {n : ℤ} {x : X}

structure Scope (Q : Model (↥W → A)) (T : Kernel (↥W → A) J) (Y : Kernel (↥W → A) I)
    (V : Set Site) (k : ℕ) (r δ η : ℝ) : Prop where
  exterior : T.Uses Vᶜ
  positive : ∀ o, 0 < Q.charge T o
  faithful : Q.Faithful T k r δ η
  joint : Q.Faithful (Y.join T) k r δ η
  accurate : Q.Accurate T Y (Expense.empty _) k r δ η

namespace Layer

variable [Nonempty A] (h : Layer m N j d D p) (hc : Meet.Mixing.Interior K)
    (hB : TreeJet.Layout.budget m N ≤ B) (hb : Baseline U s n) (hu : Consistent U s n)
    {r δ η : ℝ}

local notation "S" => box (extentBox m j)
local notation "Z" => Layout.domain m j
local notation "V" => TreeJet.Layout.outer m j d p
local notation "T" => h.place.sample hc
local notation "Q" => table hb Z x
local notation "b" => Entry.cost N j
local notation "R" => TreeJet.Layout.inner m (j^N) D p
local notation "G" => TreeJet.Layout.outer m (j^N) D p

include hu hB in
set_option maxHeartbeats 1700000 in
theorem scope (ht : Transferable K B j k r δ η Q) (hs : StableLaw K B j k r δ η Q) :
    Scope (table hb S x) (h.target hc) (h.source.read hc) ↑V k r δ η := by
  have hn : j ≤ B*j := Nat.le_mul_of_pos_left _ (by unfold TreeJet.Layout.budget at hB; omega)
  have hh : b ≤ j*b := Nat.le_mul_of_pos_left _ h.place.positive
  have hv := (h.middle hc).mono (Set.Subset.refl _) hh
  have hw := (h.place.annular hc).mono (Set.Subset.refl _) hh
  have he : Disjoint (↑R : Set Site) (↑G \ ↑R) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hf := hs hn (Entry.joined_sensed hB h.place.large hv.bundle hw.bundle he)
  have hg := hs hn ((h.place.sensor hc).bundle.sensed.widen
    (Entry.cost_le hB h.place.large))
  have hm := (bundle_test h.place hc hB ht hv.bundle).self
  refine ⟨h.exterior hc,?_,(h.pull hc).faithful hb hu x hg,
    ((h.pull_relay hc).join (h.pull hc)).faithful hb hu x hf,
    (h.pull hc).accurate hb hu x (h.pull_relay hc) (Pull.empty _) hm⟩
  exact fun o => sum_pos (fun u _ => mul_pos ((table hb S x).positive u)
    (UniqueCFT.Report.Law.positive _ o)) univ_nonempty

include hB in
theorem raised (ht : Transferable K B j k r δ η Q)
    (hd : 320*width m ≤ D) (hy : ‖p-width m • y‖ ≤ 3*(width m:ℝ)) :
    Tested Q T (Entry.sample K (0,{y}) (Restore.Terminal.parent_mem h.place hc hd hy))
      ↑G k r δ η := by
  have hh : Entry.Single K j (j*b) Z ↑R (0,{y}) := by
    refine ⟨h.place.positive,?_,Restore.Terminal.parent_mem h.place hc hd hy,
      coe_subset.mpr (Restore.Terminal.child_near h.place hc hd hy)⟩
    rw [card_singleton]
    exact Nat.mul_pos h.place.positive (Nat.pow_pos h.place.positive)
  exact bundle_test h.place hc hB ht hh.bundle

end Layer
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
