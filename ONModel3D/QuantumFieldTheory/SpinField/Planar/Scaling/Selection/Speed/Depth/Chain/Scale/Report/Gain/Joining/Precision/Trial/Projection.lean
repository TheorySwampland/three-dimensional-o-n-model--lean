module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Raw

/-! Compress only after extracting the scalar normalization.
The zero-depth residual convention is unnecessary at the chosen
strictly positive depth. -/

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

theorem vector_projected (j i b : ℕ) (hk : k ≠ 0) (c : Fin 2) :
    s.vector j i b k c = factor s j i b k •
      projected s.R (colors s.mark (s.input b)) c k := by
  rw [Signal.vector,Signal.piece,smul_smul,s.R.compressed s.mark hk,projected,
    Letter.Period.Magnetic.Report.Replacement.main_apply]
  rfl

theorem clipped_projected (h : Slot.Room F u θ γ) (hs : Size F r j i)
    (hf : Fits F u r m j i p) (b : ℕ) (hk : k ≠ 0) :
    Acceleration.Menu.clip (r/2) r
        (Acceleration.Menu.wordGraph h p r m j i (s.vector j i b k)) =
      (factor s j i b k)^p.size •
        toSingle r ((Acceleration.Menu.inner hs h hf).product θ h.fit.one h.upper
          (fun x => projected s.R (colors s.mark (s.input b)) (p.color x) k)) := by
  rw [Acceleration.Menu.wordGraph,dite_eq_left hf,Acceleration.Menu.restricted hs h hf]
  simp only [Function.comp_def,vector_projected s j i b hk]
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => factor s j i b k)
      (fun x => projected s.R (colors s.mark (s.input b)) (p.color x) k),
    prod_const,card_univ,Fintype.card_fin,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
