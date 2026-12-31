module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Grown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The unweighted estimate for opposite layers with its dependence on
the moment order retained. This permits a moment order comparable
to the volume when the local density is removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory

open Finset
open Carrier.Contact (rate across_rate)
variable {ν : ProbabilityMeasure Ω}

theorem growth (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ k : ℕ, 1 ≤ k → Spread ν k (rate B k ^ k) := by
  obtain ⟨B,hB,hx⟩ := across_rate hν 4
  refine ⟨B,hB,fun k hk L c a b j hj hab => ?_⟩
  let a' : Site := fun i => c i + (2*L+1)*a i - L - 1
  let b' : Site := fun i => c i + (2*L+1)*b i + L + 1
  let g := (2*L+1)*((b j - a j).toNat - 1) + 1
  have hw : (0:ℤ) < 2*L+1 := by positivity
  have hg : ((g:ℕ):ℤ) = (2*L+1)*(b j - a j - 1) + 1 := by
    unfold g
    push_cast
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
  have hg₂ : 2 ≤ g := by
    have : (2*(L:ℤ)+1)*1 ≤ (2*L+1)*(b j - a j - 1) := mul_le_mul_of_nonneg_left (by omega) hw.le
    omega
  have hnear : region c L (slab a b j (a j)) = (cuboid a' b').filter
      fun x => x j ≤ c j + (2*L+1)*a j + L := by
    rw [← region_cells]
    ext x
    rw [Block.mem_region,slab,mem_filter,mem_filter,Block.mem_region]
    refine and_congr_right fun hx => ?_
    have hi : Block.index c L x j = (x j - c j + L)/(2*L+1) := by simp [Block.index,Block.width]
    have hx' := (mem_cells.mp hx j).1
    rw [← hx'.ge_iff_eq',hi,← Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul hw]
    constructor <;> intro h <;> linarith only [h]
  have hfar : region c L (slab a b j (b j)) = (cuboid a' b').filter
      fun x => c j + (2*L+1)*b j - L ≤ x j := by
    rw [← region_cells]
    ext x
    rw [Block.mem_region,slab,mem_filter,mem_filter,Block.mem_region]
    refine and_congr_right fun hx => ?_
    have hi : Block.index c L x j = (x j - c j + L)/(2*L+1) := by simp [Block.index,Block.width]
    have hx' := (mem_cells.mp hx j).2
    rw [← hx'.ge_iff_eq,hi,Int.le_ediv_iff_mul_le hw]
    constructor <;> intro h <;> linarith only [h]
  have ht := hx a' b' j (c j + (2*L+1)*a j + L) (c j + (2*L+1)*b j - L) g (4*g) hg₂
    (by rw [hg]; linarith only []) (by simp only [b']; omega) le_rfl fun i => by
      have h₁ : (2*(L:ℤ)+1)*(b i - a i) ≤ (2*L+1)*(b j - a j) :=
        mul_le_mul_of_nonneg_left (hab i) hw.le
      have h₂ : (2*(L:ℤ)+1)*2 ≤ (2*L+1)*(b j - a j) := mul_le_mul_of_nonneg_left hj hw.le
      push_cast
      rw [hg]
      simp only [a',b']
      linarith only [h₁,h₂,(Int.natCast_nonneg L)]
  rw [region_cells,hnear,hfar]
  exact ht.moment hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
