module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source

/-! Put two local preparations on the physical lattice. Their
translated product and each individual source are unchanged by the
placement. The two walls have exactly the radii used by the trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement

open Filter MeasureTheory StatisticalMechanics
open Thermal.Ring (inner)
open Single (depth)
open Stress.Fixed (prediction)
open Wall (Geometry nearScale farScale vacuum)
open scoped Topology

variable {B K n t r : ℕ} {d M : ℝ}
variable {x : Site} {X Z : Wall.Observable}

theorem near_box (hB : 8 < B) (hK : 256 ≤ K) (ht : 2 ≤ t) (hr : 4 * t ≤ depth B K n true) :
    box t ⊆ box (Wall.small B K n) := by
  have hi := Ring.inner_pos hB hK
  have hm : depth B K n true ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊ := by
    apply Nat.floor_mono
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_left hi.le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) B])
  apply Critical.Cut.box_subset
  unfold Wall.small
  omega

theorem far_box (hB : 8 < B) (hf : Ring.Fits B K n) :
    Source.far (depth B K n false) ⊆ (box (Wall.large B n) : Set Site)ᶜ := by
  intro y hy hm
  have hh := (Critical.mem_box_norm.mp hm).trans (Nat.cast_le.mpr (Nat.sub_le (4*B*n) 1))
  change 3 * (↑(16 * B * n : ℕ) : ℝ) ≤ 2 * ‖y‖ at hy
  push_cast at hh hy
  have hn := hf.outer_steps
  have hp : 0 < (B : ℝ) * n := by positivity
  linarith only [hh,hy,hp]

theorem exists_pair (hB : 8 < B) (hK : 256 ≤ K) (hf : Ring.Fits B K n)
    (hs : 1 ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊)
    (ht : 2 ≤ t) (ht' : 4 * t ≤ depth B K n true)
    (hr : 1 ≤ r) (hxr : 40 * (r : ℝ) ≤ ‖x‖) (hx : 40 * (↑(4 * B * n : ℕ) : ℝ) ≤ ‖x‖)
    (hX : ∀ σ, 0 ≤ X σ) (hZ : ∀ σ, 0 ≤ Z σ)
    (hi : DependsOn X (box t : Set Site)) (ho : DependsOn Z (box r : Set Site))
    (hI : nearScale B K d * prediction X t ≤ M)
    (hO : farScale B d * prediction Z r ≤ M) :
    ∃ p : Wall.Pair, Geometry p B K n ∧ p.X = X ∧
      (∀ σ, p.Y σ = Z (shift x σ)) ∧ Source.Prepared p B K n d M := by
  let p : Wall.Pair := {
    A := box (Wall.small B K n)
    D := box (Wall.large B n)
    nested := Wall.nested hB hK hf hs
    X := X
    Y := ⟨_, Z.continuous.comp (continuous_shift x)⟩
    near := hi.mono (Finset.coe_subset.mpr (near_box hB hK ht ht'))
    far := (Source.translated_far hxr hx ho).mono (far_box hB hf)
    near_nonneg := hX
    far_nonneg := fun _ => hZ _ }
  exact ⟨p,⟨hB,hK,hf,hs,rfl,rfl⟩,rfl,fun _ => rfl,
    ⟨⟨t,ht,ht',hi,hI⟩,⟨r,x,Z,hr,hxr,hx,ho,fun _ => rfl,hO⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement
end
