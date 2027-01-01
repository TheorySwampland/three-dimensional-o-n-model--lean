module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Project

/-! Choose a stage whose hidden sites lie over the current support, including channels with empty cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

open Magnetic.Word.Survey.History (Stage stage)

variable {b : ℕ} {F : (↥S → A) → I → ℝ}

theorem select_stage (hc : Meet.Mixing.Interior K) (hF : Sensed K b (n+1) F) :
    ∃ d : Stage K b n F, d.hidden ⊆ S.image (Block.index 0 m) := by
  by_cases h : K.cell.Nonempty
  · exact ⟨stage hF,image hc h (stage hF).covers⟩
  have hh := empty hF (not_nonempty_iff_eq_empty.mp h)
  rw [Sensed] at hh
  obtain ⟨T,ht,hT,f,hf,rfl⟩ := hh
  have hu : K.support ∅ ⊆ S := by simp [Channel.support]
  have hg : privateLaw (S := ∅) (A := A) (I := Unit) (fun _ _ => 1) := by
    constructor <;> simp
  refine ⟨⟨T,ht,hT,∅,hu,Unit,(fun _ _ => 1),
    Sensed.lower (Subset.refl _) (by simp) hg,fun _ => f,fun _ => hf,?_⟩,empty_subset _⟩
  intro x i
  simp only [Fintype.sum_unique,one_mul,Law.mean_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
