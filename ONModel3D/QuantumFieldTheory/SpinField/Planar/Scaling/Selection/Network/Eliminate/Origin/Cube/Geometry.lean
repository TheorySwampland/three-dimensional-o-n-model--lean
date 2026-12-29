module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving
public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.Euclidean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A lattice cube whose physical half-width converges is a moving
rectangular observation. Small cubes fit strictly inside the unit sphere. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube

open QFTInfra.Foundation Critical Recovery Filter
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open scoped Topology

def region (t : ℝ) : Set (Point 2) := {x | ∀ j, |x j| < t}

theorem moving {a : ℕ → Spacing} {N : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (hr : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t)) :
    Block.Unit.Moving (region t) a (fun i => (box (N i) : Set Site)) := by
  let lo : Point 2 := fun _ => -t
  let hi : Point 2 := fun _ => t
  let e (i : ℕ) : Site × Site := (fun _ => -(N i : ℤ), fun _ => (N i : ℤ))
  refine ⟨lo, hi, e, fun j => ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
  · change -t < t
    linarith
  · refine tendsto_pi_nhds.mpr fun j => ?_
    simpa only [location, lo, e, Int.cast_neg, Int.cast_natCast, mul_neg] using hr.neg
  · refine tendsto_pi_nhds.mpr fun j => ?_
    simpa only [location, hi, e, Int.cast_natCast] using hr
  · ext x
    exact forall_congr' fun j => abs_lt
  · apply Eventually.of_forall
    intro i
    ext x
    simp only [Finset.mem_coe, mem_rect, e, box, Fintype.mem_piFinset, Finset.mem_Icc]

theorem region_subset_unit {t : ℝ} (ht : t < 1 / 4) :
    region t ⊆ {x | radius (x - (0 : Point 2)) < 1} := by
  intro x hx
  change radius (x - 0) < 1
  rw [sub_zero, radius, Real.sqrt_lt' zero_lt_one]
  have h (j : Fin 3) : (x j) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hx j).trans ht).le _
  calc
    _ ≤ ∑ _j : Fin 3, (1 / 4 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => h j
    _ < _ := by norm_num [Fin.sum_univ_three]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
end
