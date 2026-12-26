module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Kernel
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Elementary
import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Projection

/-! The arithmetic mean of the two strong squared coordinates minus the
outer square is constant on each projection fibre. Its zero-field response
is an integral of the basic pendant densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace
open Compare (continuous_coordinate abs_coordinate_le)
open Moderate.Pressure (base integral_base)

variable {N : ℕ+} {a b c : Fin N}

def radial (a b c : Fin N) (y : Spin N) :=
  1 / 2 * (y.val a ^ 2 - y.val b ^ 2) + (y.val b ^ 2 - y.val c ^ 2)

theorem continuous_radial (a b c : Fin N) : Continuous (radial a b c) :=
  ((((continuous_coordinate a).pow 2).sub ((continuous_coordinate b).pow 2)).const_mul _).add
    (((continuous_coordinate b).pow 2).sub ((continuous_coordinate c).pow 2))

theorem abs_radial_le (a b c : Fin N) (y : Spin N) : |radial a b c y| ≤ 1 := by
  have h1 (i : Fin N) := (sq_le_one_iff_abs_le_one _).mpr (abs_coordinate_le y i)
  unfold radial
  exact abs_le.mpr ⟨by linarith only [sq_nonneg (y.val a), sq_nonneg (y.val b), h1 c],
    by linarith only [h1 a, h1 b, sq_nonneg (y.val c)]⟩

theorem radial_join (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (d : Disc a b) (t : Circle) :
    radial a b c (joinSpin hab (d, t)) = radial a b c (joinSpin hab (d, 1)) := by
  have ht (z : Circle) := Hidden.norm_spinProj_sq_add hab (joinSpin hab (d, z))
  simp only [spinProj_joinSpin] at ht
  unfold radial
  rw [joinSpin_other hab d t c hca hcb, joinSpin_other hab d 1 c hca hcb]
  linarith only [ht t, ht 1]

def blend (hab : a ≠ b) (c : Fin N) (y : Spin N) :=
  ∫ d, radial a b c (joinSpin hab (d, 1)) * density hab d y ∂discLaw a b

theorem leaf_radial (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (y : Spin N) :
    Compare.leaf a b 0 0 (radial a b c) y = (base N)⁻¹ * blend hab c y := by
  let g (r : Spin N) := radial a b c r * Real.exp ⟪y.val, r.val⟫_ℝ
  have hc : Continuous g := (continuous_radial a b c).mul
    (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).rexp
  have hp := joinSpin_preserving hab
  have hm := integral_map (μ := (discLaw a b).prod XY.uniform)
    hp.measurable.aemeasurable (f := g) hc.aestronglyMeasurable
  rw [hp.map_eq, integral_prod (fun q => g (joinSpin hab q))
    (Record.integrable_continuous (hc.comp (continuous_joinSpin hab)))]
    at hm
  simp only [Compare.leaf, Compare.pull_zero, integral_base, inv_mul_eq_div]
  refine congrArg (· / base N) (hm.trans ?_)
  unfold blend
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  simp only [g, radial_join hab hca hcb d, density, integral_const_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
