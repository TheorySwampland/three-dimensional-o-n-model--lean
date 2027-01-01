module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Regular

/-! A retained point stays at its original physical site.
Every other child is the point of the empty family. -/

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
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (blank stack_mem)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Acceleration.Support (point single toSingle Fiber)
open Mark.Tree (nodes mem_nodes)
variable {O : Space F ((scale F ℓ).val/2) (scale F ℓ).val {0} →L[ℝ] ℝ}

def key := e.trans (indices m).symm.toEmbedding

def filled (x : Fin n → Slot.Local F u) :=
  Function.extend (key e) x (fun _ => blank F u)

theorem padded_points (x : Fin n → Slot.Local F u) :
    padded θ e (Slot.point θ ∘ x) = Slot.point θ ∘ filled e x := by
  funext j
  change Function.extend (key e) _ _ j = Slot.point θ (Function.extend (key e) _ _ j)
  by_cases hj : ∃ i, key e i = j
  · obtain ⟨i,rfl⟩ := hj
    rw [(key e).injective.extend_apply,(key e).injective.extend_apply]
    rfl
  rw [Function.extend_apply' _ _ _ hj,Function.extend_apply' _ _ _ hj]
  rfl

theorem occupied (x : Fin n → Slot.Local F u) (i : Fin n) :
    (layout ℓ D hu (indices m).toEmbedding).families (filled e x) (key e i) =
      (layout ℓ D hu e).families x i := by
  have he : (indices m).toEmbedding (key e i) = e i :=
    (indices m).apply_symm_apply _
  rw [Letter.Period.Magnetic.Placement.Layout.families,filled,(key e).injective.extend_apply]
  change Letter.Period.Magnetic.Placement.place
    (r • Letter.Period.Magnetic.Report.center ((indices m).toEmbedding (key e i))) _ _ = _
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
