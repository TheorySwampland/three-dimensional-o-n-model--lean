module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Leg

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-!
# The error in replacing the product cutoff by radial cutoffs

A discrepancy between a telescoping leg cutoff and its radial factor
can occur only when two distinct magnetic legs are near the center.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Slice.Leg
variable {n j : ℕ} {k : Fin n} {r : ℝ} {Y : Config 2 (n+1)}

def radial (j : ℕ) (k : Fin n) (Y : Config 2 (n+1)) : ℝ :=
  1 - radialCut j (Y 0 - Y k.succ)

def overlap (j : ℕ) (k : Fin n) (Y : Config 2 (n+1)) : ℝ :=
  legMask j true k Y - radial j k Y

theorem radial_continuous (j : ℕ) (k : Fin n) : Continuous (radial j k) :=
  continuous_const.sub ((radialCut_smooth j).continuous.comp
    ((continuous_apply 0).sub (continuous_apply k.succ)))

theorem overlap_continuous (j : ℕ) (k : Fin n) : Continuous (overlap j k) := by
  have hc (i : Fin n) : Continuous (legCut j true k i) := by
    unfold legCut
    split
    · simpa only [shellCut, innerCut, ite_true, Pi.sub_def] using!
        (continuous_const (y := (1:ℝ))).sub (radialCut_smooth j).continuous
    · unfold stagedCut
      split
      · simp only [innerCut, ite_true]
        exact continuous_const
      · exact (radialCut_smooth j).continuous
  exact (continuous_finsetProd _ fun i _ => (hc i).comp
    ((continuous_apply 0).sub (continuous_apply i.succ))).sub (radial_continuous j k)

theorem radial_mem (j : ℕ) (k : Fin n) (Y : Config 2 (n+1)) :
    radial j k Y ∈ Set.Icc (0 : ℝ) 1 := by
  simpa only [radial, shellCut, innerCut, ite_true] using
    shellCut_mem_Icc j true (Y 0 - Y k.succ)

theorem radial_le (j : ℕ) (k : Fin n) (Y : Config 2 (n+1)) : |radial j k Y| ≤ 1 :=
  (abs_of_nonneg (radial_mem _ _ _).1).trans_le (radial_mem _ _ _).2

theorem overlap_le (j : ℕ) (k : Fin n) (Y : Config 2 (n+1)) : |overlap j k Y| ≤ 1 := by
  have hl : 0 ≤ legMask j true k Y :=
    Finset.prod_nonneg fun i _ => (legCut_mem_Icc j true k i _).1
  have hu : legMask j true k Y ≤ 1 := by
    unfold legMask
    exact (Finset.prod_le_prod₀ (fun i _ => (legCut_mem_Icc j true k i _).1)
      (fun i _ => (legCut_mem_Icc j true k i _).2)).trans_eq (by simp)
  have h := radial_mem j k Y
  unfold overlap
  exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩

theorem radial_near (hj : 2 * shellSize j ≤ r) (hn : radial j k Y ≠ 0) : Y ∈ ball k r := by
  have hs : shellCut j true (Y 0 - Y k.succ) ≠ 0 := by
    simpa [radial, shellCut, innerCut] using hn
  change ‖Y k.succ - Y 0‖ ≤ r
  rw [norm_sub_rev]
  exact (Collision.norm_le_radius _).trans ((shellCut_near hs).le.trans hj)

theorem overlap_near (hj : 2 * shellSize j ≤ r) (hn : overlap j k Y ≠ 0) :
    NearPair r Y := by
  let P := ∏ i ∈ Finset.univ.erase k, legCut j true k i (Y 0 - Y i.succ)
  have he : legMask j true k Y = radial j k Y * P := by
    unfold legMask
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp [P, radial, legCut, shellCut, innerCut]
  have hk : radial j k Y ≠ 0 := by
    intro hz
    exact hn (by simp [overlap, he, hz])
  by_contra hb
  have hp : P = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hik := (Finset.mem_erase.mp hi).1
    have hz : radial j i Y = 0 := by
      by_contra h
      exact hb ⟨i,k,hik,radial_near hj h,radial_near hj hk⟩
    have hh : radialCut j (Y 0 - Y i.succ) = 1 := (sub_eq_zero.mp hz).symm
    simp [legCut, hik, stagedCut, innerCut, hh]
  exact hn (by simp [overlap, he, hp])

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
