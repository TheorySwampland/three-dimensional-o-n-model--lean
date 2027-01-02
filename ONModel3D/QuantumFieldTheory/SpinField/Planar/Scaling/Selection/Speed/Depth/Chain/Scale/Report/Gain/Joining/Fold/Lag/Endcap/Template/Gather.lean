module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Word

/-! Combine the independently reported template legs using their actual disjoint annuli. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Locality (Packed)
open scoped Classical Topology

variable {A I : Type} [Fintype A] [Fintype I]
    {m j n N k : ℕ} {S : Finset Site} {D : Set Site}
    {K : Channel (width m) A} {Q : Model (↥S → A)}
    {B E W r : ℝ}

variable {U : I → Set Site} {R : I → Entry.Ring} {X : I → (↥S → A) → Direction}

set_option maxHeartbeats 1800000 in
theorem gather (h : ∀ i, Entry.Single K n (Entry.cost N n) S (U i) (R i))
    (ha : Pairwise fun i l => Disjoint (U i) (U l)) (hD : ∀ i, U i ⊆ D)
    (hn : Fintype.card I ≤ n) (hB : 1 ≤ B) (he : 0 ≤ E) (hw : 0 ≤ W)
    (hf : ∀ i, ∃ f, Prediction Q k r (U i) (Entry.sample K (R i) (h i).within) (X i) f B E ∧
      ∀ o, testNorm k r (f o) ≤ W) :
    Packed K Q n N k r D (∏ i, X i) (B^Fintype.card I)
      (E*Fintype.card I*B^Fintype.card I) (W^Fintype.card I) := by
  choose f hp hv using hf
  have family : Entry.Family K n (Entry.cost N n) S D R := by
    refine ⟨fun i => (h i).mono (hD i) le_rfl,fun i l hi => ?_⟩
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (ha hi) ((h i).localize hx) ((h l).localize hy)
  let P := fun i => Entry.sample K (R i) (h i).within
  have ht (i : I) : Weight Q k r (U i) (X i) (TreeJet.report (P i) (f i)) B E 1 := by
    rw [Weight,pow_one,Nat.cast_one,mul_one]
    exact (hp i).link.mono (Set.Subset.refl _) le_rfl (le_mul_of_one_le_right he hB)
  have hu := Weight.product univ (w := fun _ => 1) (fun i _ => ht i)
    (fun _ _ _ _ hne => ha hne)
  have hs : (⋃ i ∈ (univ : Finset I), U i) ⊆ D :=
    Set.iUnion_subset fun i => Set.iUnion_subset fun _ => hD i
  rw [Weight,report_independent] at hu
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at hu
  exact ⟨_,inferInstance,family.read,(fun y => ∏ i, f i (y i)),
    ⟨family.bundle (Nat.mul_le_mul_right _ hn)⟩,
    ⟨hu.mono hs le_rfl le_rfl,product_bound (zero_le_one.trans hB) fun i => (hp i).bound⟩,
    product_bound hw hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template
end
