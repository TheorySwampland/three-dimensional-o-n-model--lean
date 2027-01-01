module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Background

/-! Before any price is inserted, summing a complete microscopic word gives exactly the unit graph in the original cell. -/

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

open Acceleration.Support (Space toSingle)
variable (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect) (θ : Wide)
open Acceleration.Support (point unit)
open Letter.Period.Magnetic.Initial.Place (blank)
open Letter.Period.Magnetic.Report (vacuum)

variable {A : Type} [Fintype A] (Y : A → Mass F u)

theorem word_total (hY : ∑ a, Y a = vacuum F u θ) :
    ∑ w, word ℓ D hu hp θ Y w = point θ (unit F (r/2) r {0}) := by
  let e := indices m
  let G := assemble ℓ D hu hp θ e.toEmbedding
  have h₁ : (∑ w, word ℓ D hu hp θ Y w) = G (fun _ => ∑ a, Y a) := by
    rw [G.map_sum (fun _ => Y)]
    exact Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl A)) _ _ (fun _ => rfl)
  have hf : ∀ w : Flow.Family, w.1 = 0 → w = Letter.Period.Magnetic.Placement.empty := by
    rintro ⟨n,v⟩ hn
    change n = 0 at hn
    subst n
    exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))
  let L := layout ℓ D hu e.toEmbedding
  have he : (L.assemble (fun _ => blank F u)).val =
      Letter.Period.Magnetic.Placement.empty :=
    hf _ (Seed.stack_zero (L.families (fun _ => blank F u)) (fun _ => rfl))
  rw [h₁,hY]
  exact (assemble_point ℓ D hu hp θ e.toEmbedding (fun _ => blank F u)).trans
    (congrArg (point θ) (Subtype.ext he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
