module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Angle

/-! The angle-dependent singlet return is a mixed inner
product of the same centered states. No vacuum or odd channel
remains in this identity. -/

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

open Crossing (pattern alternating reversed polarization)
open Crossing.Spectrum (partialWave)

variable (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ) {z : ℂ} (hz : ‖z‖ = 1)
    (ht : 0 < t) (ht' : t < 1)
include h ht ht'

theorem shot_size (hv : radius v = 1) :
    ‖shot r.K Δ t v‖^2 = Bond.Singlet.read r.K Δ (t^2) := by
  obtain ⟨U,hU,he,_⟩ := align (axis_unit.trans hv.symm)
  have hh := spatial_inner h.conformal hU (shot r.K Δ t unitAxis) (shot r.K Δ t unitAxis)
  rw [move_shot h hU axis_unit ht ht',he,shot_axis ht ht',
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_sq r h] at hh
  exact hh

theorem shot_vacuum (hv : radius v = 1) :
    ⟪vacuum r.K Δ,shot r.K Δ t v⟫_ℝ = 0 := by
  obtain ⟨U,hU,he,_⟩ := align (axis_unit.trans hv.symm)
  have hh := spatial_inner h.conformal hU (vacuum r.K Δ) (shot r.K Δ t unitAxis)
  rw [move_vacuum h hU,move_shot h hU axis_unit ht ht',he,shot_axis ht ht',
    centered,inner_sub_right,unit_pair r h,vacuum_unit r h,sub_self] at hh
  exact hh

include hz

theorem cross_trace :
    let a := ((t^2:ℝ):ℂ)*z
    ⟪shell r.K Δ ht ht',traceAt r.K Δ (t • point z) (-(t • point z))⟫_ℝ =
      Spectrum.value μ a .singlet := by
  intro a
  have hi := interior hz ht ht'
  have hn : ‖a‖ = t^2 := by
    rw [show a = ((t^2:ℝ):ℂ)*z from rfl,norm_mul,hz,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hh : Spectrum.value μ a .singlet =
      (pattern (r.K 4) Δ alternating a + pattern (r.K 4) Δ reversed a) / 2 := by
    rw [r.resolution.alternate a hi,r.resolution.reverse a hi]
    ring
  have hh' := average (fun l => r.K 4 l (point ∘ frame a))
  rw [shell,traceAt,radius_antipodal,radius_smul ht.le,point_unit hz,mul_one,
    real_inner_smul_left,real_inner_smul_right,sum_inner]
  simp only [inner_sum,angular_gram r h hz ht ht']
  have hp : (4 * t^2)^(2*Δ) = (2*t)^(2*Δ) * (2*t)^(2*Δ) := by
    rw [show 4 * t^2 = 2*t * (2*t) by ring,Real.mul_rpow (by positivity) (by positivity)]
  rw [hh]
  unfold pattern
  erw [hn,hp,← mul_add,mul_div_assoc,← Finset.sum_add_distrib,Finset.sum_div]
  have hs : (∑ l, (polarization alternating l * r.K 4 l (point ∘ frame a) +
      polarization reversed l * r.K 4 l (point ∘ frame a)) / 2) =
      (∑ i : Fin 2, ∑ j : Fin 2, r.K 4 ![j,j,i,i] (point ∘ frame a)) / 4 := by
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) hh'
    ring
  erw [hs]
  unfold a
  ring

theorem cross_shot :
    ⟪shot r.K Δ t unitAxis,shot r.K Δ t (point z)⟫_ℝ =
      ∫ x, partialWave (((t^2:ℝ):ℂ)*z) x ∂μ .singlet := by
  rw [shot_axis ht ht',centered,inner_sub_left,shot_vacuum r h ht ht' (point_unit hz),
    sub_zero,shot,pairAt,inner_sub_right,cross_trace r h hz ht ht',real_inner_comm,unit_pair r h]
  simp [Spectrum.value]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
