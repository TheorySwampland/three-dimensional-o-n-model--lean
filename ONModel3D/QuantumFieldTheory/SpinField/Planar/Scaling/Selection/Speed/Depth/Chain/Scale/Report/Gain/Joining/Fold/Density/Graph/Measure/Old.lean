module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Lattice

/-! The old part of a mixed reading is a ready subword outside the inserted template. Its multiplicities and continuous coordinates are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

def Old (b : Book κ) (t : F.Tone) (ε : ℝ) (j : ℕ) (z : Point 2) (R : ℝ)
    (w : Multiset Leg) : Prop :=
  ∃ u : Words t, Ready ε t j u ∧
    (∀ a ∈ u, R < radius ((lettersAt b t a).1-z)) ∧ u.map (lettersAt b t) = w

theorem old_zero (b : Book κ) (t : F.Tone) (ε : ℝ) (j : ℕ) (z : Point 2) (R : ℝ) :
    Old b t ε j z R 0 := by
  refine ⟨0,?_,by simp,Multiset.map_zero _⟩
  exact ⟨⟨by simp,Multiset.nodup_zero,by simp⟩,by simp,by simp,by simp⟩

theorem old_word (hu : Ready ε t j u) (hr : ∀ a ∈ u, R < radius ((lettersAt b t a).1-z)) :
    Old b t ε j z R (u.map (lettersAt b t)) :=
  ⟨u,hu,hr,rfl⟩

theorem old_original (hu : Ready ε t j u) (hr : ∀ a ∈ u, R < radius ((lettersAt b t a).1-z)) :
    Supported (Old b t ε j z R) (Limb.original b t u) := by
  rw [Limb.original,← Multiset.map_map]
  exact supported (Or.inl (old_word hu hr))

def Mixed (O : Multiset Leg → Prop) (P : ℕ) (w : Multiset Leg) : Prop :=
  ∃ x y : Multiset Leg, (O x ∨ x = 0) ∧ y.card ≤ P ∧ w = x+y

theorem Mixed.read (h : Mixed O P w) (ha : Agrees L L' O P) :
    L' (w.map (token Direction)).prod = L (w.map (token Direction)).prod := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  exact ha x hx y hy

theorem Mixed.old (h : Mixed (Old b t ε j z R) P w) :
    ∃ u : Words t, Ready ε t j u ∧
      (∀ a ∈ u, R < radius ((lettersAt b t a).1-z)) ∧
      ∃ y : Multiset Leg, y.card ≤ P ∧ w = u.map (lettersAt b t)+y := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  obtain ⟨u,hu,hr,rfl⟩ := hx.elim id fun he => he.symm ▸ old_zero b t ε j z R
  exact ⟨u,hu,hr,y,hy,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
