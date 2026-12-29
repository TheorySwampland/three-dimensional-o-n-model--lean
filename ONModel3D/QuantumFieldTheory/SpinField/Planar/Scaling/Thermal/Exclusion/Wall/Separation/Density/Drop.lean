module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.MoveTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Tangent
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Use successively thinner subintervals of a single lattice gap
to move the observation down. The physical displacement is bounded
by the reciprocal of the subdivision parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

open Stress.Fixed.Shell.Slide (ratioCost)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def gap (n : ℕ) := ratioCost * (2*n)

def down (i : Fin 3) (r : ℕ) : Site := Pi.single i (-(r:ℤ))

def descent (i : Fin 3) (n : ι → ℕ) (m : ℕ) (a : ι) : Site :=
  down i (gap (n a / (m+1)))

theorem down_mem (i : Fin 3) {r N : ℕ} (h : r ≤ N) : down i r ∈ box N := by
  rw [box_mem_iff]
  intro k
  by_cases he : k = i
  · rw [down,he,Pi.single_eq_same]
    omega
  rw [down,Pi.single_eq_of_ne he]
  omega

theorem gap_mono : Monotone gap :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

theorem gap_div (n m : ℕ) : gap (n / (m+1)) * (m+1) ≤ gap n := by
  rw [gap,gap,mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self n _))

theorem down_position (h : Realizes ν S p u Q) (j : ℕ) (i : Fin 3) {n : ℕ} (m : ℕ)
    (hn : gap n ≤ u j) :
    ‖Stress.position (Window.mesh h j) (down i (gap (n/(m+1))))‖ ≤
      1 / ((m:ℝ)+1) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (m+1))).mpr
  intro k
  change ‖(u j : ℝ)⁻¹ * ((down i (gap (n/(m+1))) k : ℤ) : ℝ)‖ ≤ _
  by_cases he : k = i
  · rw [down,he,Pi.single_eq_same,Int.cast_neg,Int.cast_natCast,
      Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (u j:ℝ)⁻¹),
      abs_of_nonneg (Nat.cast_nonneg _),inv_mul_le_iff₀ (by exact_mod_cast h.pos j),
      mul_one_div,le_div_iff₀ (by positivity)]
    exact_mod_cast (gap_div n m).trans hn
  rw [down,Pi.single_eq_of_ne he,Int.cast_zero,mul_zero,norm_zero]
  positivity

theorem descent_small (h : Realizes ν S p u Q) (i : Fin 3) {n : ι → ℕ}
    (hn : ∀ᶠ a in l, gap (n a) ≤ u (j a)) :
    Tendsto (placement h (j ∘ Prod.snd) (Function.uncurry (descent i n)))
      (atTop.curry l) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  apply eventually_curry_iff.mpr
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he] with m hm
  filter_upwards [hn] with a ha
  rw [dist_zero_right]
  exact (down_position h _ i m ha).trans_lt hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
