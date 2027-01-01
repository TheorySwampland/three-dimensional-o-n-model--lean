module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Nodes

/-! Tested exterior readings remain tested in each input mass
after ordinary placement, also when some slots carry the vacuum. -/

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

structure Consistent (F : Frame κ) (ℓ : ℕ) (θ : Wide)
    (O : Space F ((scale F ℓ).val/2) (scale F ℓ).val {0} →L[ℝ] ℝ) : Prop where
  tested : Tested O
  equal : ∀ x y : Fiber F ((scale F ℓ).val/2) (scale F ℓ).val {0},
    nodes x.val = nodes y.val → O (point θ x) = O (point θ y)

theorem assembled_test (ho : Tested O) :
    Separate (F := F) (u := u) (n := n) (fun x : Fin n → Mass F u => O (assemble ℓ D hu hp θ e x)) := by
  obtain ⟨t,ht⟩ := ho
  intro y i
  simp only [ht]
  exact product_tested (layout ℓ D hu e) θ hp hu y i (N.pre (single r) Acceleration.Support.measurable_single t)

theorem padding_update (x : Fin n → Mass F u) (i : Fin n) (M : Mass F u) :
    padded θ e (Function.update x i M) =
      Function.update (padded θ e x) ((indices m).symm (e i)) M := by
  let a := e.trans (indices m).symm.toEmbedding
  change Function.extend a _ _ = Function.update _ (a i) _
  unfold padded
  funext j
  by_cases hj : ∃ k, a k = j
  · obtain ⟨k,rfl⟩ := hj
    rw [a.injective.extend_apply]
    by_cases hk : k = i
    · subst k; rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne hk,Function.update_of_ne (a.injective.ne hk)]
    exact (a.injective.extend_apply _ _ k).symm
  rw [Function.update_of_ne (show j ≠ a i from fun he => hj ⟨i,he.symm⟩),
    Function.extend_apply' _ _ _ hj]
  rw [Function.extend_apply' _ _ _ hj]

theorem separate_padded (ho : Tested O) :
    Separate (F := F) (u := u) (n := n) (fun x : Fin n → Mass F u => O (full ℓ D hu hp θ (padded θ e x))) := by
  intro y i
  simp only [padding_update]
  exact assembled_test ℓ D hu hp θ (indices m).toEmbedding ho (padded θ e y) ((indices m).symm (e i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
