module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Integrable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Price.Ball
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exponent below three halves leaves the square of the
displacement kernel integrable in the three-dimensional difference. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response


open MeasureTheory Filter
open QFTInfra.Foundation
open scoped Topology


open Stress.Geometry
open scoped Pointwise

theorem gap_mem {C : Set (Point 2)} (hC : IsCompact C) {α : ℝ} (hl : 0 < α)
    (hu : α < 3/2) :
    MemLp (fun z : Point 2 × Point 2 => Lattice.gap α z.1 z.2) 2
      ((volume.restrict C).prod (volume.restrict C)) := by
  have hi : IntegrableOn (fun u => radius u ^ (-2*α)) (C-C) :=
    (FirstZero.Pencil.locally_integrable_power hl hu).integrableOn_isCompact (compact_gap hC)
  have hj := difference hC hi fun _ hx _ hy => Set.sub_mem_sub hx hy
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hj
  have hm : Measurable (fun z : Point 2 × Point 2 => Lattice.gap α z.1 z.2) :=
    measurable_const.add ((continuous_radius.measurable.comp
      (measurable_fst.sub measurable_snd)).pow_const _)
  let : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hk := integrable_const (μ := (volume.restrict C).prod (volume.restrict C)) (1:ℝ)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (((hk.add hj).const_mul 2).mono' (hm.pow_const 2).aestronglyMeasurable
      (.of_forall fun z => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _),Pi.add_apply,Lattice.gap]
  have hr : 0 ≤ radius (z.1-z.2) := Real.sqrt_nonneg _
  rw [show -2*α = (-α)*(2:ℕ) by push_cast; ring,Real.rpow_mul_natCast hr]
  linarith only [sq_nonneg (1-radius (z.1-z.2)^(-α))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
