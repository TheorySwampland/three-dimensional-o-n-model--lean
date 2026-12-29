module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Measure
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Integrable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Price.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Squaring both moving-diagonal fees still gives an integrable
radial singularity. The two sites on opposite sides are separated. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer

open scoped Topology

variable {s α : ℝ}

open scoped Pointwise

namespace Zone

variable (Z : Zone)

private theorem gap_square {x y : Point 2} (hxy : x ≠ y) :
    gap α x y ^ 2 ≤ 2 * cross α x y := by
  have hr := radius_pos (sub_ne_zero.mpr hxy)
  rw [gap,cross,show -2*α = -α + -α by ring,Real.rpow_add hr]
  linarith only [sq_nonneg (1-radius (x-y)^(-α))]

theorem integrable_quad (hl : 0 < α) (hu : α < 3/2) (b c : Bool) :
    Integrable (fun u => (Z.quad α b).fee u * (Z.quad α c).fee u) Z.double := by
  let F (u : Location × Location) := cross α u.1.1 u.2.1 * cross α u.1.2 u.2.2
  let : Measure.IsAddHaarMeasure (volume : Measure Location) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Point 2)) (volume : Measure (Point 2))
  have hr (S : Set (Point 2)) (hS : IsCompact S) :
      IntegrableOn (fun u => 1 + radius u ^ (-2*α)) (S - S) :=
    (integrableOn_const (compact_gap hS).measure_lt_top.ne).add
      ((FirstZero.Pencil.locally_integrable_power hl hu).integrableOn_isCompact (compact_gap hS))
  have hd := (hr _ Z.compact_left).mul_prod (hr _ Z.compact_right)
  rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hd
  have hf : IntegrableOn F Z.clear :=
    (difference Z.site_compact hd (fun _ ha _ hb =>
      ⟨Set.sub_mem_sub ha.1 hb.1,Set.sub_mem_sub ha.2 hb.2⟩)).mono_set Set.inter_subset_left
  have hi := (Z.integrable_double F).mp hf
  have hm (f g : ↥Z.clear → Point 2) (h₁ : Measurable f) (h₂ : Measurable g) :
      Measurable fun u => gap α (f u) (g u) :=
    measurable_const.add ((continuous_radius.measurable.comp (h₁.sub h₂)).pow_const _)
  have hb : Measurable (fun u => (Z.quad α b).fee u) := by
    simp only [quad_fee]
    exact (hm _ _ measurable_subtypeVal.fst.fst measurable_subtypeVal.snd.fst).mul
      (hm _ _ measurable_subtypeVal.fst.snd measurable_subtypeVal.snd.snd)
  have hc : Measurable (fun u => (Z.quad α c).fee u) := by
    simpa only [quad_fee] using hb
  refine (hi.const_mul 4).mono' (hb.mul hc).aestronglyMeasurable (.of_forall fun u => ?_)
  simp only [quad_fee]
  rw [← sq,Real.norm_of_nonneg (sq_nonneg _),mul_pow]
  refine (mul_le_mul (gap_square u.property.2.1) (gap_square u.property.2.2)
    (sq_nonneg _) ((sq_nonneg _).trans (gap_square u.property.2.1))).trans_eq ?_
  unfold F
  ring

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
