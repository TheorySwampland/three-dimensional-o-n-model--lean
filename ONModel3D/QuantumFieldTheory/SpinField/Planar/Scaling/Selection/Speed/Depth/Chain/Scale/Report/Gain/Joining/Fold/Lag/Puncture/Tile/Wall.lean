module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Membership
import Mathlib.Tactic.Positivity

/-! One union of outer and inner boundary layers covers every membership error. The two axial holes use the length of the same occurrence as the magnetic hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open Critical Network MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready)
open Contact (Words)
open Survey (Index)
open Real (exp)
open scoped Topology Classical symmDiff

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {j : ℕ} {a v R r δ ε σ : ℝ} {x y z : Point 2} {i c : Site}

def inner (b : Book κ) (u : Words t) (δ v : ℝ) (n : Fin u.toList.length) :=
  let r := scale b u n
  band (center u n) (r*δ) v ∪ band 0 (r*δ) v ∪ band (axis r) (r*δ) v

def wall (b : Book κ) (u : Words t) (δ R v : ℝ) :=
  (band (origin t) R v ∪ band 0 R v) ∪ ⋃ n, inner b u δ v n

theorem not_lost {A B : Set (Point 2)} (h : x ∈ A ↔ x ∈ B) : x ∉ A ∆ B := by
  intro hx
  rcases mem_symmDiff.mp hx with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact hb (h.mp ha)
  · exact ha (h.mpr hb)

theorem subset (b : Book κ) (hu : Ready ε t j u)
    (hδ : δ ∈ Icc (0:ℝ) 1) (hR : 0 ≤ R) :
    lost b j u δ R ⊆ wall b u δ R (3*(Signal.step F j).val) := by
  intro x hx
  by_contra h
  have ho : x ∉ band (origin t) R (3*(Signal.step F j).val) :=
    fun hh => h (Or.inl (Or.inl hh))
  have ho' : x ∉ band 0 R (3*(Signal.step F j).val) :=
    fun hh => h (Or.inl (Or.inr hh))
  have hi (n) : x ∉ inner b u δ (3*(Signal.step F j).val) n :=
    fun hh => h (Or.inr (mem_iUnion.mpr ⟨n,hh⟩))
  rcases hx with hx | hx
  · exact not_lost (main_agree hu hδ hR ho
      (b := b) (fun n hh => hi n (Or.inl (Or.inl hh)))) hx
  obtain ⟨i,hx⟩ := mem_iUnion.mp hx
  have hn := hi (Target.numbering b j u i)
  exact not_lost (side_agree hu i hδ hR ho' (fun hh => hn (Or.inl (Or.inr hh)))
    (fun hh => hn (Or.inr hh))) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
