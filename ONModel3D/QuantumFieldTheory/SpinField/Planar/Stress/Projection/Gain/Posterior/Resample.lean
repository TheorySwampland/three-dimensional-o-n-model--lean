module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# Separate prediction inside the larger free box
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


open StatisticalMechanics (neighborhood)
open Displacement.Report (wall)
open StatisticalMechanics.PhaseDiagram.XY.Current.Packing (neighborhood_move_subset)

variable {x y : Site} {b R : ℕ}

theorem neighborhood_shift (hr : 0 < r) (hR : 2*r ≤ R) (hx : x ∈ box R) :
    neighborhood (move x (box (r-1))) ⊆ box (4*R) :=
  (neighborhood_move_subset x _).trans ((Finset.map_subset_map.mpr
    ((Critical.Activation.neighborhood_box _).trans
      (Cut.box_subset (by omega : r-1+1 ≤ 4*r)))).trans (inside hx hR))

theorem remote (hd : 16*(r:ℝ) < dist x y) (hY : Local r Y) :
    DependsOn (shift y Y) (↑(move x (box (r-1))) : Set Site)ᶜ := by
  intro σ τ he
  refine hY.depends fun z hz => he (y+z) (fun h => ?_)
  have hm : y + z - x ∈ box (r-1) := (mem_move x _).mp (by simpa using h)
  have h₁ := norm_sub_le (y + z - x) z
  rw [show y+z-x-z = y-x by abel, ← dist_eq_norm, dist_comm] at h₁
  refine hd.not_ge (h₁.trans ((add_le_add (mem_box_norm.mp hm) (mem_box_norm.mp hz)).trans ?_))
  have ht : ((r-1:ℕ):ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
  linarith [Nat.cast_nonneg (α := ℝ) r]

theorem resample (hr : 0 < r) (hR : 2*r ≤ R) (hx : x ∈ box R)
    (hd : 16*(r:ℝ) < dist x y) (hX : Local r X) (hY : Local r Y) :
    (∫ ω, shift x X ω * shift y Y ω ∂(freeCube R).toMeasure) =
      ∫ ω, shift x (wall r X) ω * shift y Y ω ∂(freeCube R).toMeasure := by
  have hu := Gap.Report.integral_free_update (neighborhood_shift hr hR hx)
    (hX.bounded.translate x) (hY.bounded.translate y) (remote hd hY)
  have he : shift x (wall r X) = gibbsAverage (move x (box (r-1))) (shift x X) :=
    gibbsAverage_shift hX.bounded.1 x _
  rw [he]
  exact hu

theorem Costs.predictions (h : Costs b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    (hx : x ∈ box R) (hy : y ∈ box R) (hd : 16*(r:ℝ) < dist x y)
    (hX : Local r X) (hY : Local r Y) :
    |∫ ω, shift x X ω * shift y Y ω ∂(freeCube R).toMeasure| ≤
      C^2 * (prediction X r * prediction Y r) := by
  have ht : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (h.lower.trans hr)
  rw [resample ht hR hx hd hX hY]
  simp_rw [mul_comm (shift x (wall r X) _) (shift y Y _)]
  rw [resample ht hR hy (by rw [dist_comm]; exact hd) hY (hX.wall ht)]
  refine (abs_integral_le_integral_abs).trans ?_
  simp_rw [abs_mul, mul_comm |shift y (wall r Y) _| |shift x (wall r X) _|]
  rw [prediction_wall hX.bounded.1, prediction_wall hY.bounded.1]
  exact h.two hr hR hx hy hd (hX.wall ht) (hY.wall ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end
