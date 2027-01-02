module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Cost

/-! Place each input on an actual bundle of disjoint annuli. Track the bound of the original observable separately from the bound of the reported value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m j n N k : ℕ} {S : Finset Site} {D U V : Set Site}
    {K : Channel (width m) A} {Q : Model (↥S → A)}
    {P : Kernel (↥S → A) I} {R : Kernel (↥S → A) J}
    {X Y : (↥S → A) → Direction} {f : I → Direction} {g : J → Direction}
    {r B E W B' E' W' : ℝ}

def Packed (K : Channel (width m) A) (Q : Model (↥S → A)) (n N k : ℕ) (r : ℝ)
    (D : Set Site) (X : (↥S → A) → Direction) (B E W : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : Kernel (↥S → A) I) (f : I → Direction),
    Nonempty (Entry.Bundle K n (n*Entry.cost N n) D P) ∧
    Prediction Q k r D P X f B E ∧ ∀ i, testNorm k r (f i) ≤ W

theorem Packed.mono (h : Packed K Q n N k r D X B E W)
    (hb : B ≤ B') (he : E ≤ E') (hw : W ≤ W') :
    Packed K Q n N k r D X B' E' W' := by
  obtain ⟨I,hI,P,f,hP,hp,hf⟩ := h
  exact ⟨I,hI,P,f,hP,hp.mono (Set.Subset.refl _) hb he,fun i => (hf i).trans hw⟩

theorem Packed.bound (h : Packed K Q n N k r D X B E W) (i : ↥S → A) :
    testNorm k r (X i) ≤ B := by
  obtain ⟨I,hI,P,f,_,hp,_⟩ := h
  exact hp.link.left.bound i

theorem direct (h : Entry.Bundle K n (n*Entry.cost N n) D P)
    (hw : 0 ≤ W) (hf : ∀ i, testNorm k r (f i) ≤ W) :
    Packed K Q n N k r D (TreeJet.report P f) W 0 W := by
  have hu : Located P D := fun _ _ e => h.reads e
  exact ⟨I,inferInstance,P,f,⟨h⟩,⟨Pair.refl (hu.guard _ hw hf),hf⟩,hf⟩

theorem jointly (hn : 2 ≤ n) (hU : Entry.Bundle K n (Entry.cost N n) U P)
    (hV : Entry.Bundle K n (Entry.cost N n) V R) (hs : Disjoint U V)
    (hd : U ∪ V ⊆ D) (h : Prediction Q k r U P X f B E) (h' : Prediction Q k r V R Y g B' E')
    (hW : 0 ≤ W) (hf : ∀ i, testNorm k r (f i) ≤ W)
    (hg : ∀ i, testNorm k r (g i) ≤ W') :
    Packed K Q n N k r D (X*Y) (B*B') (E*B'+B*E') (W*W') := by
  have hc : Entry.cost N n + Entry.cost N n ≤ n*Entry.cost N n := by
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ hn
  have h₀ := (h.link.mul h'.link hs).mono hd le_rfl le_rfl
  rw [TreeJet.report_mul] at h₀
  refine ⟨I × J,inferInstance,P.join R,(fun o => f o.1*g o.2),
    ⟨(hU.join hV hs).mono hd hc⟩,⟨h₀,fun o => ?_⟩,fun o => ?_⟩
  · exact (map_mul_le_mul ..).trans
      (mul_le_mul (h.bound o.1) (h'.bound o.2) (apply_nonneg ..) h.link.left.nonneg)
  exact (map_mul_le_mul ..).trans (mul_le_mul (hf o.1) (hg o.2) (apply_nonneg ..) hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality
end
