module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Commutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reverse only the original legs of a mixed program. Every cut template keeps its original chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Mixed (labels lift)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} [Fintype κ] (b : Book κ) (L : Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ)) (B : Spacing) {σ : Diagram.Shape}
    (x p : Diagram.Data σ) (z : Diagram.Chain σ → Atlas.Space) (w : Atlas.Space)

def edit : Cut.Atom σ → Space ℝ
  | .inl i => sign ℝ negative (token ℝ (p.1 i))
  | .inr t => token ℝ (labels b B x p z w (.inr t))

omit [Fintype κ] in
theorem points (i : Diagram.Chain σ) (j : ℕ) (a : Stress.Insertion.Radial.Word)
    (y : Fin a.length → QFTInfra.Foundation.Point 2) :
    ((Cut.points i j a y).map (edit b B x p z w)).prod =
      ((Cut.points i j a y).map (token ℝ ∘ labels b B x p z w)).prod := by
  rw [Cut.points,Multiset.map_map,Multiset.map_map]
  rfl

omit [Fintype κ] in
theorem inner (i : Diagram.Chain σ) (j : ℕ) (k : κ) :
    Source.value L (edit b B x p z w) (Book.key D)
      (((b.scheme σ).wall i j).inside k) =
      lift ℝ (z i) w (b.front ℝ (Book.sphere B (x.2 i) j) k) := by
  rw [← Mixed.inward b L D B x p z w,Book.scheme,Cut.scheme]
  dsimp only
  rw [Source.combine,Source.combine]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Source.word,Source.word,points]

omit [Fintype κ] in
theorem outer (i : Diagram.Chain σ) (j : ℕ) (k : κ) :
    Source.value L (edit b B x p z w) (Book.key D)
      (((b.scheme σ).wall i j).outside k) =
      lift ℝ (z i) w (b.rear ℝ (Book.sphere B (x.2 i) j) k) := by
  rw [← Mixed.outward b L D B x p z w,Book.scheme,Cut.scheme]
  dsimp only
  rw [Source.combine,Source.combine]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Source.word,Source.word,points]

theorem wall (i : Diagram.Chain σ) (P : Cut.Program (Cut.Atom σ) (Cut.Key σ κ)) (n : ℕ) :
    Source.value L (edit b B x p z w) (Book.key D)
      (Cut.Wall.packet ((b.scheme σ).wall i) P n) =
      Mixed.chain b L D B w (z i) (x.2 i)
        (Source.value L (edit b B x p z w) (Book.key D) P) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Cut.Wall.packet,Source.erase,Mixed.chain,Mixed.project,ih]
    simp only [inner,outer]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
