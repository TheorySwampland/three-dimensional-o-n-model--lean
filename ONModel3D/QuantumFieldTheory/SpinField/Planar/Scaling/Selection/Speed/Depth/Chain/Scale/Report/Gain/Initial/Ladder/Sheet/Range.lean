module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Precision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform choices for testing either a single height partition or
the two partitions of adjacent scales. The allowed regrouping factor
is fixed before the precision and the subdivision of the rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory StatisticalMechanics Critical NonGaussian Filter
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band.Tree (combine width_combine)
open Recovery.Letter.Piece (Index)
open Equator.Window
open Threshold (boxSum_mono boxSum_pos)
open Block (width)

structure Range (ν : Mesh.Grid.Law) (ε : ℝ) (G q : ℕ) (m : ℝ) where
  K : ℝ
  δ : ℝ
  τ : ℝ
  wide : ℝ
  narrow : ℝ
  N : ℕ
  height : 0 < q
  positive : 0 < m
  broad : 0 < wide
  thin : 0 < narrow
  large : 2 ≤ K
  reserve : 0 < τ
  half : τ ≤ δ/2
  rate : ∀ L g : ℕ, g ≤ G →
    boxSum ν (width (combine g L)) / boxSum ν (width L) ∈ Set.Icc 1 (K/2)
  cost : ∀ g ≤ G, (box g).card * τ ≤ δ/2
  single : ∀ L ≥ N, Valid ν ε δ (Index q) q wide K m L
  double : ∀ L ≥ N, Valid ν ε δ ((↥(box 1) × Index q) ⊕ Index q) q narrow K m L

variable {ν : Mesh.Grid.Law} {ε η B : ℝ}

private theorem scale (hν : IsFreeBoundaryState betaChi ν) (G : ℕ) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ L g : ℕ, g ≤ G →
      boxSum ν (width (combine g L)) / boxSum ν (width L) ∈ Set.Icc 1 (K/2) := by
  let W := slidingConstant * (width G:ℝ)^2
  refine ⟨2 * max 1 W,by linarith only [le_max_left (1:ℝ) W],fun L g hg => ?_⟩
  have hl := Block.width_pos L
  have hlg : width L ≤ width (combine g L) := by exact_mod_cast child_width g L
  have hw : width (combine g L) ≤ width G * width L := by
    rw [width_combine,Nat.mul_comm (width L)]
    exact Nat.mul_le_mul_right _ (by unfold width; omega)
  have hs := Recovery.Relay.Screen.precision hν zero_le_one hl (Block.width_pos G) hw
  rw [one_mul,div_le_div_iff₀ (boxSum_pos hν _) (boxSum_pos hν _),one_mul] at hs
  refine ⟨(one_le_div (boxSum_pos hν _)).mpr (boxSum_mono hν hlg),?_⟩
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  exact ((div_le_iff₀ (boxSum_pos hν _)).mpr hs).trans (le_max_right _ _)

private theorem cost {δ : ℝ} (hδ : 0 < δ) (G : ℕ) :
    ∃ τ > (0:ℝ), τ ≤ δ/2 ∧ ∀ g ≤ G, (box g).card * τ ≤ δ/2 := by
  let C := 1 + ((box G).card : ℝ)
  have hC : 0 < C := by unfold C; positivity
  let τ := δ/2/C
  have hτ : 0 < τ := div_pos (half_pos hδ) hC
  have he : C * τ = δ/2 := mul_div_cancel₀ _ hC.ne'
  refine ⟨τ,hτ,le_trans ?_ he.le,fun g hg => le_trans ?_ he.le⟩
  · exact le_mul_of_one_le_left hτ.le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card
      (Cut.box_subset hg))).trans (le_add_of_nonneg_left zero_le_one)) hτ.le

theorem ranges (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hB : 0 < B)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) B r) (hA : Ramp.Shell.Average ν)
    (hε : 0 < ε) (G : ℕ) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q ≥ q₀, ∀ᶠ m : ℝ in atTop, Nonempty (Range ν ε G q m) := by
  obtain ⟨δ,hδ,q₀,hq,h⟩ := valid hν ht hη hB hg hA hε
  obtain ⟨K,hK,hs⟩ := scale hν G
  obtain ⟨τ,hτ,hhalf,hc⟩ := cost hδ G
  have hv := h K (one_le_two.trans hK)
  refine ⟨q₀,hq,fun q hq' => ?_⟩
  filter_upwards [hv (Index q),hv ((↥(box 1) × Index q) ⊕ Index q),eventually_gt_atTop 0]
    with m h₁ h₂ hm
  obtain ⟨d,hd,h₁⟩ := h₁
  obtain ⟨d',hd',h₂⟩ := h₂
  obtain ⟨N,hN⟩ := (h₁.and h₂).exists_forall_of_atTop
  exact ⟨⟨K,δ,τ,d,d',N,hq.trans_le hq',hm,hd,hd',hK,hτ,hhalf,hs,hc,
    fun L hL => (hN L hL).1 q hq',fun L hL => (hN L hL).2 q hq'⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
