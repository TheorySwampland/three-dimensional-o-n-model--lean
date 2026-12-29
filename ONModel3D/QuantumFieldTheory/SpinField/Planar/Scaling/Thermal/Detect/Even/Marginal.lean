module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Pin
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Bounds

/-!
# The one-block marginal in a reflected box

The marginal with all upper bonds cut is exactly the marginal in the
lower half. Restoring the upper bonds increases its aligned value.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Even
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory NonGaussian WallGate
open XY.Current (internalBonds mem_internal internal_mono)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {β : ℝ}

namespace Half

open Stress.Fixed.Construction.Displacement.Even.Half

variable (D : Half) {A : Finset Site}

theorem kept_marginal (A : Finset Site) :
    marginal (region D.full A)
        (graphWeight (Angle.start D.full) (Angle.stop D.full) (Hole.kept β D.full D.left)) 1 =
      marginal (region D.left A) (siteWeight β D.left) 1 := by
  have hf (z : Pair ↥D.left) :
      fixAngles (region D.full A) 1 (D.join z) ∘ D.leftIn = fixAngles (region D.left A) 1 z.1 := by
    funext i
    rw [Function.comp_apply, fixAngles, fixAngles, D.join_left]
    simp only [mem_region, leftIn, Pi.one_apply]
  rw [marginal, marginal, pinned, pinned, ← D.preserving.integral_comp',
    ← D.preserving.integral_comp']
  simp only [(Half.kept_left D), hf,
    show ∀ z, D.join z ∘ D.leftIn = z.1 from fun z => funext (D.join_left z)]
  rw [integral_fun_fst (fun u => siteWeight β D.left (fixAngles (region D.left A) 1 u)),
    integral_fun_fst (siteWeight β D.left), probReal_univ, one_smul, one_smul]

theorem marginal_lower [Coupling β] (A : Finset Site) :
    marginal (region D.left A) (siteWeight β D.left) 1 ≤
      marginal (region D.full A) (siteWeight β D.full) 1 := by
  rw [← (Half.kept_marginal D), siteWeight, graphWeight_eq, graphWeight_eq]
  exact marginal_one_le _ _ (Hole.kept_nonneg _ _) (Hole.kept_le _ _)

theorem kept_cut (e : ↥(internalBonds D.full)) (he : Hole.kept β D.full D.left e ≠ β) :
    Angle.start D.full e ∈ region D.full D.upper ∧ Angle.stop D.full e ∈ region D.full D.upper := by
  obtain ⟨hx,hy⟩ := mem_internal.mp e.property
  have hh : (D.h : ℤ) ≤ e.val.1 2 ∧ (D.h : ℤ) ≤ target e.val 2 := by
    have hm : e.val.1 2 ≤ target e.val 2 ∧ target e.val 2 ≤ e.val.1 2 + 1 := by
      simp only [target, Pi.add_apply, Pi.single_apply]
      split <;> omega
    rcases Finset.mem_union.mp hx with h | h
    · have ht := (Finset.mem_union.mp hy).resolve_left (fun h' => he (ite_eq_left ⟨h, h'⟩))
      have := D.above ht
      omega
    · have := D.above h
      omega
  exact ⟨mem_region.mpr (Finset.mem_filter.mpr ⟨hx, hh.1⟩),
    mem_region.mpr (Finset.mem_filter.mpr ⟨hy, hh.2⟩)⟩

theorem marginal_upper [Coupling β] {C : ℝ} (hd : Disjoint A D.upper)
    (hc : Angle.UniformCross D.full A D.upper C) (hC : C ≤ 1 / 4) :
    marginal (region D.full A) (siteWeight β D.full) 1 ≤
      (1 + 8 * C ^ 2) * marginal (region D.left A) (siteWeight β D.left) 1 := by
  rw [← (Half.kept_marginal D)]
  exact Tube.marginal_upper_small (region_disjoint hd) (Hole.kept_nonneg (β := β) _ _)
      (Hole.kept_le (β := β) _ _)
    (Half.kept_cut D) (Hole.kept_cross (β := β) hd hc D.left) hC 1

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even
end
