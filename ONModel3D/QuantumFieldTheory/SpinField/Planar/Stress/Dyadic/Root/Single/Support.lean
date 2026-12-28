module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Separate

/-! Support of a single grid at either clipping depth. Both endpoint
sets are finite and are measured in the common lattice coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {b : Bool} {x : Point 2} {g : SpinGroup 3} {L R δ : ℝ} {i : Site}

def singleBand (b : Bool) (L δ : ℝ) (inner : Bool) : Finset Site :=
  (box N.reach).filter fun u => if inner then ‖u‖ ≤ 3 * δ * (N.length b * L)
    else 40 * δ * (N.length b * L) < ‖u‖

def support (b : Bool) (x : Point 2) (g : SpinGroup 3) (i : Site) : Finset Site :=
  (box N.reach).filter fun u =>
    ‖Grid.embed u - Grid.Net.center N.k (N.length b) x g i‖ ≤ N.length b / 2

def relative (g : SpinGroup 3) (i : Site) : Point 2 := Grid.turn g (Grid.Net.relative N.k i)

theorem mem_support {u : Site} :
    u ∈ N.support b x g i ↔ u ∈ box N.reach ∧
      ‖Grid.embed u - (offset x + N.length b • N.relative g i)‖ ≤ N.length b / 2 :=
  Finset.mem_filter

theorem length_reach (h : R ≤ N.depth b) : Grid.Net.reach (N.length b) R ≤ N.reach := by
  rw [← N.reach_eq b]
  have hp := N.length_pos b
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem local_support (h : R ≤ N.depth b) (ν : Grid.Law) (x : Point 2)
    (g : SpinGroup 3) (i : Site) (a : ℝ) (t : Option Posterior.Axis) (u : Fin 2) :
    DependsOn (W.channel ν (Grid.Net.reach (N.length b) R) N.k (N.length b) g a
      (Grid.Net.center N.k (N.length b) x g i) t u)
      (N.support b x g i : Set Site) := by
  intro σ τ he
  unfold Grid.Window.channel Signal.field
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hw : W.weight ν N.k (N.length b) g a (Grid.Net.center N.k (N.length b) x g i)
      t y = 0
  · rw [hw,zero_mul,zero_mul]
  rw [he y (N.mem_support.mpr ⟨Critical.Cut.box_subset (N.length_reach h) hy,
    W.weight_support N.hk (N.length_four b) hw⟩)]

theorem support_near (hδ : 1 ≤ δ * L) (h : ‖N.relative g i‖ ≤ δ * L) :
    N.support b x g i ⊆ N.singleBand b L δ true := by
  intro u hu
  obtain ⟨hb,hd⟩ := N.mem_support.mp hu
  refine Finset.mem_filter.mpr ⟨hb,?_⟩
  have hl := (N.length_pos b).le
  have hs := mul_le_mul_of_nonneg_left h hl
  have ht := mul_le_mul_of_nonneg_left hδ hl
  have hp := norm_add_le (offset x) (N.length b • N.relative g i)
  rw [norm_smul,Real.norm_of_nonneg hl] at hp
  have he := norm_le_norm_sub_add (Grid.embed u) (offset x + N.length b • N.relative g i)
  rw [Grid.norm_embed] at he
  change ‖u‖ ≤ 3 * δ * (N.length b * L)
  linarith only [hd,hs,ht,hp,he,norm_offset_le x,N.length_four b]

theorem support_far (hδ : 1 ≤ δ * L) (h : 48 * δ * L ≤ ‖N.relative g i‖) :
    N.support b x g i ⊆ N.singleBand b L δ false := by
  intro u hu
  obtain ⟨hb,hd⟩ := N.mem_support.mp hu
  refine Finset.mem_filter.mpr ⟨hb,?_⟩
  have hl := (N.length_pos b).le
  have hs := mul_le_mul_of_nonneg_left h hl
  have ht := mul_le_mul_of_nonneg_left hδ hl
  have hp := norm_sub_le (offset x + N.length b • N.relative g i) (offset x)
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hl] at hp
  have he := norm_le_norm_sub_add (offset x + N.length b • N.relative g i) (Grid.embed u)
  rw [norm_sub_rev,Grid.norm_embed] at he
  change 40 * δ * (N.length b * L) < ‖u‖
  linarith only [hd,hs,ht,hp,he,norm_offset_le x,N.length_four b]

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
