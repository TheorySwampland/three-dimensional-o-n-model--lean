module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Dominated
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# A common outer law for conditional moments

Cut before the outer wall and keep the inner cube intact. Every
bounded test in the inner cube has the same comparison measure on
the outer wall.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Posterior
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}

open WallGate (Cost shells face rim)
open StatisticalMechanics (updateLaw)

variable {b : ℕ}

theorem Costs.outer_bound [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hs : 8*r < s)
    (hX : Local r X) (hH : OnWall s H) :
    (∫ ω, |X ω| * |H ω| ∂(freeCube β s).toMeasure) ≤
      C * A * (∫ ω, |X ω| ∂(freeCube β r).toMeasure) * ∫ ω, |H ω| ∂(outside β r s).toMeasure := by
  have h₀ := h.lower.trans hr
  let F := fun b : Bool => if b then X else H
  let B := fun b : Bool => if b then C else A
  have hF (i : Bool) : IsBoundedObservable (F i) := by
    cases i
    · exact hH.bounded
    · exact hX.bounded
  have hl (i : Bool) : DependsOn (F i) (face r (4*s) i : Set Site) := by
    cases i
    · refine hH.depends.mono ?_
      intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨Cut.box_subset (by omega) hx,
        fun hg => he (Cut.box_subset (by omega) hg)⟩
    · exact hX.depends
  have hB (i : Bool) : 0 < B i := by
    cases i
    · exact h.exterior_pos
    · exact h.pos
  have hc (i : Bool) : Cost β (WallGate.shell r (4*s) i) (face r (4*s) i) (rim r i) (B i) := by
    cases i
    · exact h.outer r hr (4*s) (by omega)
    · exact h.inner r hr
  have hu := (shells (by omega : 0 < r) (by omega : 8*r ≤ 4*s)).bounded_estimate
    (coupling_pos β).le ⟨0, origin_mem _⟩ hB hc hF hl
  rw [mul_assoc (C * A)]
  simp only [Fintype.prod_bool] at hu
  exact hu

theorem Costs.dominated [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hs : 8*r < s)
    (hk : 2 ≤ k) (hX : Local r X)
    (he : (∫ ω, power k X ω ∂(freeCube β r).toMeasure) ≤ B) :
    Dominated β r s (C*A*B) (power k (Report.wall β s X)) := by
  have ht : 0 < s := by omega
  have hd := wall_dependsOn (β := β) ht hX.bounded.1 (dependsOn_box_mono
      (by omega : r ≤ s) hX.depends)
  refine ⟨⟨power_bounded ((bounded_update hX.bounded) _) _,
    fun _ _ he => congrArg (fun z : ℝ => (Real.sqrt |z|)^k) (hd he), power_nonneg _ _⟩,
    fun H hH => ?_⟩
  refine (power_wall hk ht hX.bounded hH.bounded hH.depends hH.nonneg).trans ?_
  have hu := h.outer_bound hr hs (hX.power k) hH
  simp only [abs_of_nonneg (power_nonneg ..), abs_of_nonneg (hH.nonneg _)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (mul_pos h.pos h.exterior_pos).le)
    (integral_nonneg hH.nonneg))

theorem Costs.dominated_later [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hs : 8*r < s)
    (hk : 2 ≤ k) (hX : Local r X) {a : ℝ}
    (he : (∫ ω, power k (a • Report.wall β r X) ω ∂(freeCube β r).toMeasure) ≤ B) :
    Dominated β r s (C*A*B) (power k (a • Report.wall β s X)) := by
  have ht : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (h.lower.trans hr)
  have hh := h.dominated hr hs hk (((Local.wall hX) ht).smul a) he
  have hm : Report.wall β s (a • Report.wall β r X) = a • Report.wall β s X := by
    have ht' := gibbsAverage_tower (β := β) (Cut.box_subset (by omega : r-1 ≤ s-1)) hX.bounded
    funext ω
    rw [Report.wall, Pi.smul_apply]
    change (∫ τ, a * Report.wall β r X τ ∂(updateLaw β (box (s-1)) ω).toMeasure) = _
    rw [integral_const_mul]
    exact congrArg (a * ·) (congrFun ht' ω)
  rw [hm] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior
end
