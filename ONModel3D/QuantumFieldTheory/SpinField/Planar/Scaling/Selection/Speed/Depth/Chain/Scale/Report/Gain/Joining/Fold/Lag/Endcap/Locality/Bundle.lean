module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Clipped
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The original clipped word already has a complete bundle inside the first annulus. The change in volume does not change the depths of its reporting gates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality

open Critical Filter Finset Real TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (Placed domain size)
open Survey (extentBox thickness)
open scoped Classical Topology

variable {m C N j g n₀ : ℕ}

open WordJet
variable {A : Type} [Fintype A] {K : Channel (width m) A}
    {w : List Signal.Mark} {S : Finset Site}
local notation "Y₀" => Survey.shell m g (thickness 4 j)
local notation "V₀" => TreeJet.Layout.inner m ((C*j)^N) (start m j) 0

theorem sites (u : Placed m N (C*j) (start m j) 0) (h : Expense.Record K g j w) :
    Survey.sites K Y₀ w ⊆ domain m (C*j) :=
  h.parcel.inside.trans ((within u).trans (Relay.Layout.nested.trans u.window))

def bundle (u : Placed m N (C*j) (start m j) 0) (h : Expense.Record K g j w)
    (hC : 1 ≤ C) (e : Survey.sites K Y₀ w ⊆ S) :
    Entry.Bundle K (C*j) (C*j*Entry.cost N (C*j)) ↑V₀ (Density.Still.channel e) := by
  have hc := Nat.le_mul_of_pos_left j hC
  have he : Entry.cost 1 j ≤ Entry.cost N (C*j) := by
    refine (Nat.pow_le_pow_left hc _).trans (Nat.pow_le_pow_right u.positive ?_)
    have := u.exponent
    omega
  have hs : Entry.Family K (C*j) (Entry.cost N (C*j)) S ↑V₀
      (fun i : Survey.Index w => Y₀ (w.get i)) := by
    refine ⟨fun i => ?_,fun i l hne => h.parcel.remote h.interior h.base h.positive i l hne.symm⟩
    have hi := h.single i
    exact ⟨hi.depth.trans hc,hi.card.trans he,hi.within.trans e,
      coe_subset.mpr (hi.within.trans (h.parcel.inside.trans (within u)))⟩
  have hn : Fintype.card (Survey.Index w) ≤ C*j := by
    simpa only [Survey.Index,Fintype.card_fin] using h.parcel.count.trans hc
  exact hs.bundle (Nat.mul_le_mul_right _ hn)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {J r ε : ℝ}

theorem word (u : Placed m N (C*j) (start m j) 0) (h : Expense.Record K g j w)
    (hC : 1 ≤ C) (e : Survey.sites K Y₀ w ⊆ S) (hb : Baseline U s (-(j:ℤ)))
    (x : X) (mark : Fin 2 → A → ℝ) (hJ : 1 ≤ J) (ε : ℝ) (k : ℕ)
    (hr : 0 ≤ r) (hu : r ≤ 1) :
    let T := Survey.panel K Y₀ mark w
    let G := Profile.test U s (-(j:ℤ)) (S := T.sites)
    let H := Density.Still.charge J ε j w.length
    Packed K (table hb S x) (C*j) N k r ↑V₀
      (report (Density.Still.channel e) (Density.Still.clipped T G x T.legs J ε k j)) H 0 H := by
  intro T G H
  have hm : T.legs.card = w.length := Survey.panel_card K Y₀ mark w
  refine direct (bundle u h hC e) (Density.Still.charge_nonneg hJ _ _ _) ?_
  intro i
  exact (Density.Still.clipped_le hJ hr hu T G x T.legs ε k j i).trans_eq (by rw [hm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality
end
