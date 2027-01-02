module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Old

/-! Reserve a fixed number of additional locations when closing old fragments with terminal templates. Successive additions need only the sum of their cardinalities. -/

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

variable {P₀ P₁ : ℕ} {v : Multiset Leg}

theorem Mixed.empty (O : Multiset Leg → Prop) (P : ℕ) : Mixed O P 0 :=
  ⟨0,0,Or.inr rfl,by simp,by simp⟩

theorem Mixed.initial (h : O w) (P : ℕ) : Mixed O P w :=
  ⟨w,0,Or.inl h,by simp,by simp⟩

theorem Mixed.shrink (h : Mixed O P₀ w) (hp : P₀ ≤ P) : Mixed O P w := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  exact ⟨x,y,hx,hy.trans hp,hxy⟩

theorem Mixed.add (h : Mixed O P₀ w) (hv : v.card ≤ P₁) (hp : P₀+P₁ ≤ P) :
    Mixed O P (w+v) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  exact ⟨x,y+v,hx,(Multiset.card_add ..).trans_le ((Nat.add_le_add hy hv).trans hp),
    add_assoc ..⟩

theorem Agrees.extend (h : Agrees L L' O P) (hp : P₀+P₁ ≤ P) :
    Agrees L L' (Mixed O P₀) P₁ := by
  intro x hx y hy
  have hv : Mixed O P₀ x := hx.elim id fun he => he.symm ▸ Mixed.empty O P₀
  exact (hv.add hy hp).read h

theorem Agrees.reduce (h : Agrees L L' O P) (hp : P₀ ≤ P) :
    Agrees L L' O P₀ := fun w hw u hu => h w hw u (hu.trans hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
