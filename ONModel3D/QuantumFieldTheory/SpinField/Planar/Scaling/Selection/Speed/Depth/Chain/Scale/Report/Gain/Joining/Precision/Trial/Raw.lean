module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Mark

/-! Pull the one-leg normalization out of every occupied child
before comparing the raw and the compressed products. -/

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

def factor (j i b k : ℕ) :=
  Signal.units F j i Δ * s.factor b k

theorem scalar_sum (j i b k : ℕ) (c : Fin 2) :
    (∑ a, s.scalar j i b k c a • Y a) = factor s j i b k • colors s.mark Y c := by
  rw [colors_apply,smul_sum]
  exact sum_congr rfl fun a _ => by rw [smul_smul]; rfl

theorem raw_product (hY : ∑ a, Y a = vacuum F u θ) (ho : Consistent F ℓ θ O)
    (hf : Fits F u r m j i p) (hl : 0 < u) (b k : ℕ) :
    ∑ w, O (word ℓ D hu hp θ Y w) * s.weight r m j i b k p w =
      (factor s j i b k)^p.size *
      O (assemble ℓ D hu hp θ (chosen ℓ hf hl) (colors s.mark Y ∘ p.color)) := by
  rw [marked_sum ℓ Y D hu hp θ s hY ho hf hl]
  simp_rw [scalar_sum]
  have he := (assemble ℓ D hu hp θ (chosen ℓ hf hl)).map_smul_univ
    (fun _ => factor s j i b k) (fun a => colors s.mark Y (p.color a))
  rw [he,map_smul,smul_eq_mul,prod_const,card_univ,Fintype.card_fin]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
