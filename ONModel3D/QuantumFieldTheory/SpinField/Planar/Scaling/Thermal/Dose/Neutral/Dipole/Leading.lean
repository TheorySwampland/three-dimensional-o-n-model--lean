module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Scale

/-! At all energies up through the detected thermal level, an
antipodal trace couples to the same direction. Below that level
its matrix element vanishes. -/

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

variable {x : Magnetic r.K Δ} (hx : Eigen (magneticExtension r.K) Δ d x)
include h hw hd hu hx

theorem below (hl : d < e) (hv : radius v = 1) :
    ⟪x,shot r.K Δ (1/2) v⟫_ℝ = 0 := by
  have ht := (diagonal_limit r h hw hd hu hv).sqrt
  have hs : Tendsto (fun t => ‖shot r.K Δ t v‖ / t^e) (𝓝[>] 0)
      (𝓝 (Real.sqrt ((μ .singlet).real {(e,0)}))) := by
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t h₁
    rw [← div_pow,Real.sqrt_sq (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_of_lt h₁) e))]
  refine read_zero (x := x) (f := fun t => shot r.K Δ t v) hl.le hs
    (fun he => (hl.ne he).elim) ?_
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))]
    with t h₁ using eigen_shot h hx hv h₁.1 h₁.2

theorem unique (hl : d ≤ e) (hv : radius v = 1) :
    ⟪x,shot r.K Δ (1/2) v⟫_ℝ = ⟪x,base r.K Δ⟫_ℝ := by
  rw [base,← shot_axis]
  symm
  refine sub_eq_zero.mp (read_zero (x := x)
    (f := fun t => shot r.K Δ t unitAxis - shot r.K Δ t v) hl
    (direction_limit r h hw hd hu hv) (fun _ => rfl) ?_)
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))]
    with t h₁
  rw [inner_sub_right,eigen_shot h hx axis_unit h₁.1 h₁.2,
    eigen_shot h hx hv h₁.1 h₁.2,mul_sub]

theorem half_pair (hl : d ≤ e) (hv : v ≠ 0) (hv' : radius v < 1/2) :
    ⟪x,pairAt r.K Δ v (-v)⟫_ℝ = (2 * radius v)^d * ⟪x,base r.K Δ⟫_ℝ := by
  let u := (radius v)⁻¹ • v
  have hp := radius_pos hv
  have hs : radius u = 1 := by
    unfold u
    rw [radius_smul (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  have he := eigen_shot h hx hs hp hv'
  rw [unique r h hw hd hu hx hl hs,shot] at he
  simpa only [u,smul_inv_smul₀ hp.ne'] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
