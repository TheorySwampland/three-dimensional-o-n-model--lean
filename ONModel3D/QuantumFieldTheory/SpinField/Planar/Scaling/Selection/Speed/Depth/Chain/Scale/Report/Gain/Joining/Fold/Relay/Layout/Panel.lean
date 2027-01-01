module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Panel

/-! The initial panel really reveals the insertion letters. Each
successor panel uses the report at its previous index, priced on the
current wall and on its exact integer multiple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Plan

open Critical Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open scoped Classical

variable {A : Type} [Fintype A] {m N j B n i L : ℕ} {p : Site}
    {K : Channel (width m) A} {R ρ τ b r : Spacing}
    (h : Plan m N j B n p R ρ τ b r) (hc : Meet.Mixing.Interior K) (P : Sensor A 0 L)

attribute [local instance] Panel.finite

def firstPanel : Panel (↥(domain m j) → A) where
  I := ↥(initial p j) → A
  region := ↑(initial p j)
  kernel := (h.zone 0 (Nat.zero_le n)).placed.first (h.zone 0 (Nat.zero_le n)).inserted A
  charge := ((h.zone 0 (Nat.zero_le n)).placed.first
    (h.zone 0 (Nat.zero_le n)).inserted A).reference P (center 0 L p)
      (wall L B R r 0) (wall L B R r 0)

def nextPanel (i : ℕ) (hi : i ≤ n) : Panel (↥(domain m j) → A) where
  I := Entry.Output A (TreeJet.Layout.report m (j^N) (height R (level b r i)) p)
  region := ↑(TreeJet.Layout.outer m (j^N) (height R (level b r i)) p)
  kernel := (h.zone i hi).placed.sample hc
  charge := ((h.zone i hi).placed.sample hc).reference P (center 0 L p)
    (wall L B R r i) (B * wall L B R r i)

def panel : ℕ → Panel (↥(domain m j) → A)
  | 0 => h.firstPanel P
  | i+1 => h.nextPanel hc P (min i n) (min_le_right ..)

theorem panel_next (hi : i ≤ n) :
    h.panel hc P (i+1) = h.nextPanel hc P i hi := by
  simp only [panel,min_eq_left hi]

theorem before (hi : i ≤ n) :
    (h.panel hc P i).region ⊆
      ↑(TreeJet.Layout.inner m (j^N) (height R (level b r i)) p) := by
  cases i with
  | zero => exact Finset.coe_subset.mpr ((h.zone 0 hi).placed.initial_inside (h.zone 0 hi).inserted)
  | succ i =>
    rw [h.panel_next hc P (Nat.le_of_succ_le hi)]
    exact Finset.coe_subset.mpr ((h.zone _ (Nat.le_of_succ_le hi)).placed.hidden
      (h.zone _ hi).placed (h.expand i))

theorem nested (hi : i ≤ n) : (h.panel hc P i).region ⊆ (h.panel hc P (i+1)).region := by
  rw [h.panel_next hc P hi]
  exact (h.before hc P hi).trans (Finset.coe_subset.mpr Layout.nested)

variable [Nonempty A] {Q : Model (↥(domain m j) → A)} {k D : ℕ} {a δ η : ℝ}

set_option maxHeartbeats 800000 in
theorem passage (hi : i ≤ n) (hD : TreeJet.Layout.budget m N ≤ D)
    (hq : Transferable K D j k a δ η Q) :
    Passage Q k a δ η (h.panel hc P (i+1)).region
      (h.panel hc P (i+1)).kernel (h.panel hc P i).kernel := by
  rw [h.panel_next hc P hi]
  cases i with
  | zero => exact (h.zone 0 hi).placed.first_passage (h.zone 0 hi).inserted hc hD hq
  | succ i =>
    rw [h.panel_next hc P (Nat.le_of_succ_le hi)]
    exact (h.zone _ (Nat.le_of_succ_le hi)).placed.transition (h.zone _ hi).placed hc
      (h.expand i) hD hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Plan
end
