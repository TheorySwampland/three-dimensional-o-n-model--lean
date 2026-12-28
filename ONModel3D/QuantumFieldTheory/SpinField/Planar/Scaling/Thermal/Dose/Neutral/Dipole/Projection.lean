module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Flow

/-! Read the first neutral dipole as the projection of one
fixed centered word. A single energy identity transports this
projection to every smaller radius. -/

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
open scoped ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℝ}

def source (J : E →ₗᵢ[ℝ] Magnetic K Δ) : E := by
  let _ := FiniteDimensional.completeSpace ℝ E
  exact J.toContinuousLinearMap.adjoint (base K Δ)

theorem source_test (J : E →ₗᵢ[ℝ] Magnetic K Δ) (x : E) :
    ⟪x,source J⟫_ℝ = ⟪J x,base K Δ⟫_ℝ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  exact ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap _ _

variable (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ) (J : E →ₗᵢ[ℝ] Magnetic r.K Δ)
    (he : ∀ x, Eigen (magneticExtension r.K) Δ d (J x))
include h he

theorem project (x : E) (ht : 0 < t) (ht' : t < 1/2) :
    ⟪J x,centered r.K Δ ht (by linarith only [ht'])⟫_ℝ = (2*t)^d * ⟪x,source J⟫_ℝ := by
  have hu : UnitRadius (2*t) := ⟨by positivity,by linarith only [ht']⟩
  rw [← dilate h ht ht',← flow_symm h.conformal h.bounded hu,he x _ hu,real_inner_smul_left,
    source_test]

theorem bound (hs : source J ≠ 0) (ht : 0 < t) (ht' : t < 1/2) :
    ((2*t)^d)^2 * ‖source J‖^2 ≤ Bond.Singlet.read r.K Δ (t^2) := by
  let v := centered r.K Δ ht (by linarith only [ht'])
  have hh := real_inner_le_norm (J (source J)) v
  unfold v at hh
  rw [project r h J he _ ht ht',real_inner_self_eq_norm_sq,J.norm_map] at hh
  have hl : (2*t)^d * ‖source J‖ ≤ ‖v‖ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hs)
    rw [mul_assoc,← sq,mul_comm ‖v‖]
    exact hh
  rw [← mul_pow,← norm_sq r h ht (by linarith only [ht'])]
  exact pow_le_pow_left₀ (by positivity) hl _

theorem read (hs : source J ≠ 0) (ht : 0 < t) (ht' : t < 1/4) :
    ((2:ℝ)^d)^2 * ‖source J‖^2 * t^d ≤ Bond.Singlet.read r.K Δ t := by
  have hh : Real.sqrt t < 1/2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith only [ht']
  have hl := bound r h J he hs (Real.sqrt_pos.mpr ht) hh
  rw [Real.sq_sqrt ht.le,Real.mul_rpow zero_le_two (Real.sqrt_nonneg _),mul_pow,
    ← Real.rpow_mul_natCast (Real.sqrt_nonneg t),mul_comm d,
    Real.rpow_natCast_mul (Real.sqrt_nonneg t),Real.sq_sqrt ht.le] at hl
  rwa [mul_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
