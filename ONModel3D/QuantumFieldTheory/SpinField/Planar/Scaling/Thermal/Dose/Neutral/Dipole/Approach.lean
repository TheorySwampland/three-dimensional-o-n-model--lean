module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Mixed

/-! The leading normalized dipole is independent of orientation
in norm. The estimate holds for each individual recovered law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)
variable {v w : Point 2} {U : Tensor}

open NonGaussian.Pairing (WordBound)
open Crossing.Spectrum (partialWave)

variable {d e s : ℝ} {L : Bond.Line Q} (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ)
    (hw : WordBound Q) (hd : L.Dimension e) (hu : L.Dominates μ)

private theorem square_small :
    Tendsto (fun a : ℝ => a^2) (𝓝[>] 0) (𝓝[>] 0) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using ha.pow 2
  filter_upwards [self_mem_nhdsWithin] with a hh using sq_pos_of_pos hh

theorem power_square (ht : 0 < t) (e : ℝ) : (t^e)^2 = (t^2)^e := by
  rw [← Real.rpow_mul_natCast ht.le,mul_comm e,Real.rpow_natCast_mul ht.le]

include h hw hd hu

theorem diagonal_limit (hv : radius v = 1) :
    Tendsto (fun t => ‖shot r.K Δ t v‖^2 / (t^e)^2) (𝓝[>] 0)
      (𝓝 ((μ .singlet).real {(e,0)})) := by
  refine ((r.atom_limit hw hd hu).comp square_small).congr' ?_
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with t ht
  rw [Function.comp_apply,power_square ht.1,shot_size r h ht.1 ht.2 hv,
    Bond.Singlet.read_eq r (sq_pos_of_pos ht.1) (pow_lt_one₀ ht.1.le ht.2 (by decide))]
  rfl

theorem mixed_limit (hv : radius v = 1) :
    Tendsto (fun t => ⟪shot r.K Δ t unitAxis,shot r.K Δ t v⟫_ℝ / (t^e)^2)
      (𝓝[>] 0) (𝓝 ((μ .singlet).real {(e,0)})) := by
  obtain ⟨z,U,hz,hU,ha,hb⟩ := complex_direction hv
  have he (a : ℝ) (ha : 0 < a) : ‖(a:ℂ)*z‖ = a := by
    rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  refine ((angle_limit r hw hd hu (fun a => (a:ℂ)*z) he).comp square_small).congr' ?_
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with t ht
  have hh := spatial_inner h.conformal hU (shot r.K Δ t unitAxis) (shot r.K Δ t (point z))
  rw [move_shot h hU axis_unit ht.1 ht.2,ha,move_shot h hU (point_unit hz) ht.1 ht.2,hb,
    cross_shot r h hz ht.1 ht.2] at hh
  rw [Function.comp_apply,power_square ht.1,hh]

theorem direction_limit (hv : radius v = 1) :
    Tendsto (fun t => ‖shot r.K Δ t unitAxis - shot r.K Δ t v‖ / t^e)
      (𝓝[>] 0) (𝓝 0) := by
  have hh := ((diagonal_limit r h hw hd hu axis_unit).sub
    ((mixed_limit r h hw hd hu hv).const_mul 2)).add (diagonal_limit r h hw hd hu hv)
  rw [show (μ .singlet).real {(e,0)} - 2 * (μ .singlet).real {(e,0)} +
    (μ .singlet).real {(e,0)} = 0 by ring] at hh
  have hsq := hh.sqrt
  rw [Real.sqrt_zero] at hsq
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← mul_div_assoc,← sub_div,← add_div,← norm_sub_sq_real,← div_pow,
    Real.sqrt_sq (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_of_lt ht) e))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
