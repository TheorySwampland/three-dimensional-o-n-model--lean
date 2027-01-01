module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Occupied

/-! An empty child contributes no node even if the selected
children are listed in a different order. -/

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

theorem padded_nodes (x : Fin n → Slot.Local F u) :
    nodes ((layout ℓ D hu (indices m).toEmbedding).assemble (filled e x)).val =
      nodes ((layout ℓ D hu e).assemble x).val := by
  ext a
  rw [Letter.Period.Magnetic.Placement.Layout.assemble,
    Letter.Period.Magnetic.Placement.Layout.assemble,stack_mem,stack_mem]
  constructor
  · rintro ⟨j,hj⟩
    by_cases hm : ∃ i, key e i = j
    · obtain ⟨i,rfl⟩ := hm
      rw [occupied] at hj
      exact ⟨i,hj⟩
    rw [Letter.Period.Magnetic.Placement.Layout.families,filled,
      Function.extend_apply' _ _ _ hm,mem_nodes] at hj
    obtain ⟨i,_⟩ := hj
    exact Fin.elim0 i
  rintro ⟨i,hi⟩
  exact ⟨key e i,by rwa [occupied]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
