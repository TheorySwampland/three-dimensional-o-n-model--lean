module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Convex
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Path
public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Secant
public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Average

/-! A common representation of equal-time and two-time correlations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

def couple (N L : ℕ+) (β : ℝ) (m : ℕ) :=
  if m = 0 then (law N L β).map (fun s => (s,s)) else pair N L β m

instance couple_probability (N L : ℕ+) (β : ℝ) (m : ℕ) :
    IsProbabilityMeasure (couple N L β m) := by
  unfold couple
  split
  · constructor
    rw [Measure.map_apply (show Measurable fun s : Layer N L => (s,s) from measurable_id.prodMk measurable_id) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  · exact pair_probability N L β (Nat.pos_of_ne_zero ‹m ≠ 0›)

theorem couple_zero (β : ℝ) {F : Layer N L × Layer N L → ℝ} (hF : Continuous F) :
    (∫ z, F z ∂couple N L β 0) = ∫ s, F (s,s) ∂law N L β := by
  simp only [couple]
  exact integral_map (measurable_id.prodMk measurable_id).aemeasurable hF.aestronglyMeasurable

theorem couple_pos (N L : ℕ+) (β : ℝ) (hm : 0 < m) :
    couple N L β m = pair N L β m := ite_eq_right hm.ne'

theorem moment_couple (β : ℝ) (f : C(Layer N L, ℝ)) (m : ℕ) :
    moment β f m = ∫ z, f z.1 * f z.2 ∂couple N L β m := by
  cases m with
  | zero =>
    rw [moment_zero,couple_zero β (show Continuous fun z : Layer N L × Layer N L =>
      f z.1 * f z.2 from (f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd))]
    simp only [pow_two]
  | succ m =>
    rw [couple_pos N L β (Nat.succ_pos m)]
    exact moment_pair β (Nat.succ_pos m) f

theorem continuous_two (N : ℕ+) (x y : Square L) :
    Continuous fun z : Layer N L × Layer N L => ⟪(z.1 x).val, (z.2 y).val⟫_ℝ := by
  fun_prop

theorem corr_couple (N L : ℕ+) (β : ℝ) (x : Square L) (m : ℕ) :
    corr N L β x m = ∫ z, ⟪(z.1 0).val, (z.2 x).val⟫_ℝ ∂couple N L β m := by
  cases m with
  | zero => exact (couple_zero β (continuous_two N 0 x)).symm
  | succ m =>
    rw [couple_pos N L β (Nat.succ_pos m),corr,ite_eq_right (Nat.succ_ne_zero _)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
