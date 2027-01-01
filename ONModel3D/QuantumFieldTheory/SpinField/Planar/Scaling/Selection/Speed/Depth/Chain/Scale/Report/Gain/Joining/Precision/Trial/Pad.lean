module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Selection

/-! Without assuming symmetry of the outer observable,
eliminate unused child letters and retain the corresponding empty
diagrams in their original positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)

open Letter.Period.Magnetic.Report (zone Step vacuum)
open Letter.Period.Magnetic.Recovery
open Acceleration.Support (Space)

variable {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Reference.Channel (width m) A}
    (Y : A → Mass F u)
variable (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect) (θ : Wide)
    (e : Fin n ↪ Grid m)

def padded (x : Fin n → Mass F u) :=
  Function.extend (e.trans (indices m).symm.toEmbedding) x (fun _ => vacuum F u θ)

def full : Mass F u [×(box m).card]→L[ℝ] Space F (r/2) r {0} :=
  assemble ℓ D hu hp θ (indices m).toEmbedding

theorem subword (hY : ∑ a, Y a = vacuum F u θ) (f : (Fin n → A) → ℝ) :
    ∑ w : Word A m, f (w ∘ e) • word ℓ D hu hp θ Y w =
      ∑ x : Fin n → A, f x • full ℓ D hu hp θ (padded θ e (Y ∘ x)) :=
  renumber (full ℓ D hu hp θ) Y hY (indices m) e f

def Clean (O : Space F (r/2) r {0} →L[ℝ] ℝ) :=
  ∀ x : Fin n → Mass F u, O (full ℓ D hu hp θ (padded θ e x)) =
    O (assemble ℓ D hu hp θ e x)

theorem trim (hY : ∑ a, Y a = vacuum F u θ) {O : Space F (r/2) r {0} →L[ℝ] ℝ}
    (ho : Clean ℓ D hu hp θ e O) (f : (Fin n → A) → ℝ) :
    O (∑ w : Word A m, f (w ∘ e) • word ℓ D hu hp θ Y w) =
      O (∑ x : Fin n → A, f x • assemble ℓ D hu hp θ e (Y ∘ x)) := by
  rw [subword ℓ Y D hu hp θ e hY]
  simp only [map_sum,map_smul,ho _]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
