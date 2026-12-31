module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Norm
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Wall

/-! Use the uniform high moment at the terminal wall to recover every
lower moment required in the two pairings from a vanishing first moment. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
open Detect (prediction freeCube)
open Heated.Rigid.Truncate (high high_one high_nonneg)
open Synchronous (Reading)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {β : ℝ} {p P : ℕ} {w : ι → ℝ} {n : ι → ℕ}
  {B : ι → Reading}

theorem high_zero (hp : 0 < p) (hP : 2*p ≤ P) (hw : ∀ᶠ i in l, 0 < w i)
    (hb : ∃ C : ℝ, ∀ᶠ i in l, high β P (B i) (n i) ≤ C * w i)
    (ht : Tendsto (fun i => prediction β (B i) (n i) / w i) l (𝓝 0)) :
    Tendsto (fun i => high β p (B i) (n i) / w i) l (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  let A := max C 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right ..)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,hy,hε'⟩ := exists_pos_mul_lt hε (2*A)
  let x := min y 1
  have hx : 0 < x := lt_min hy one_pos
  have hl : 2*A*x < ε := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)) hε'
  filter_upwards [hw,hC,ht.eventually_le_const
    (show 0 < A * x^(Smooth.order p 0) from by positivity)] with i hi hi' h
  have hP' : 0 < P := by omega
  have hh := Smooth.interpolate (p := p) (P := P) (hp := hp) (hP := hP') (k := 0)
    (μ := (freeCube β (n i)).toMeasure) (F := Smooth.wall β (n i) (B i).continuous)
    hP (mul_pos hA hi).le hx (min_le_right y 1) (by
      rw [Smooth.cost_wall,high_one]
      exact ((div_le_iff₀ hi).mp h).trans_eq (by ring)) (by
      rw [Smooth.cost_wall,pow_zero,mul_one]
      exact hi'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hi.le))
  rw [Smooth.cost_wall] at hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (high_nonneg ..) hi.le),div_lt_iff₀ hi]
  exact hh.trans_lt (lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_right hl hi))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
