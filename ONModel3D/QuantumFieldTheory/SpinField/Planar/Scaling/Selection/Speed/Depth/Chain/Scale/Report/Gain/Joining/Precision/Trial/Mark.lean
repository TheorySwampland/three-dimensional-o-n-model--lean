module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Clean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Narrow

/-! A magnetic probe depends only on its picked child positions.
Permutation of these positions is immaterial to the full sum. -/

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
open Acceleration.Menu (Signal Fits Size picked location)
open Letter.Period.Magnetic.Report (colors colors_apply)
open Letter.Period.Magnetic.Initial (projected)
variable {p : Flow.Pattern} {j i b k : ℕ} (s : Signal A F u Δ σ)
    {γ : ℝ} {h : Slot.Room F u θ γ}

def chosen (hf : Fits F u r m j i p) (hu : 0 < u) : Fin p.size ↪ Grid m :=
  ⟨fun a => picked r (scale F j).val m (p.point a),hf.injective hu⟩

def transverse (p : Flow.Pattern) (j i b k : ℕ) (y : Fin p.size → A) :=
  ∏ a, s.scalar j i b k (p.color a) (y a)

theorem marked_sum (hY : ∑ a, Y a = vacuum F u θ) (ho : Consistent F ℓ θ O)
    (hf : Fits F u r m j i p) (hl : 0 < u) (b k : ℕ) :
    ∑ w, O (word ℓ D hu hp θ Y w) * s.weight r m j i b k p w =
      O (assemble ℓ D hu hp θ (chosen ℓ hf hl)
        (fun a => ∑ c, s.scalar j i b k (p.color a) c • Y c)) := by
  have he := trim ℓ Y D hu hp θ (chosen ℓ hf hl) hY
    (clean ℓ D hu hp θ _ ho) (transverse s p j i b k)
  have ht : assemble ℓ D hu hp θ (chosen ℓ hf hl)
        (fun a => ∑ c, s.scalar j i b k (p.color a) c • Y c) =
      ∑ x : Fin p.size → A, transverse s p j i b k x •
        assemble ℓ D hu hp θ (chosen ℓ hf hl) (Y ∘ x) := by
    rw [ContinuousMultilinearMap.map_sum]
    exact sum_congr rfl fun x _ =>
      (assemble ℓ D hu hp θ (chosen ℓ hf hl)).map_smul_univ
        (fun a => s.scalar j i b k (p.color a) (x a)) (Y ∘ x)
  rw [ht,← he,map_sum]
  exact sum_congr rfl fun w _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
