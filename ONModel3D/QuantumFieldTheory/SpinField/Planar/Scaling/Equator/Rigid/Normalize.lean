module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction

/-! A common real-component unit for the magnetic kernels, Schwinger
distributions and Wightman distributions of a single cluster law. The
axis normalization precedes the identification of either symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision NonGaussian MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

def normalizedLaw (Q : FieldLaw 2) : FieldLaw 2 :=
  Q.map fun ω => (Real.sqrt (line Q 1))⁻¹ • ω

def normalizedKernel (Q : FieldLaw 2) : Kernel 2 := fun n l x =>
  (Real.sqrt (line Q 1))⁻¹ ^ n * Magnetic.kernel Q n l x

theorem normalized_reconstruction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
      Reconstructs (normalizedLaw Q) M W ∧ RepresentsSeparated M (normalizedKernel Q) := by
  obtain ⟨M, W, hr, hk, _⟩ := Magnetic.reconstructs hν hS hp hQ
  let c : Spacing := ⟨(Real.sqrt (line Q 1))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hu)⟩
  refine ⟨_, _, reconstructs_smul hr c, fun n l => ⟨contDiffOn_const.mul (hk n l).1, ?_⟩⟩
  intro f hf hd
  obtain ⟨hi, he⟩ := (hk n l).2 f hf hd
  simp only [normalizedKernel, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc,
    smul_apply, smul_eq_mul, he, integral_const_mul]
  exact ⟨hi.const_mul _, rfl⟩

theorem normalized_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1) :
    normalizedKernel Q 2 ![0,0] ![0, Pi.single 0 1] = 1 := by
  have hz : (0 : Point 2) ≠ Pi.single 0 1 := by
    intro he
    simpa using congrFun he 0
  have hr : radius (0 - (Pi.single 0 1 : Point 2)) = 1 := by
    norm_num [radius, Pi.single_apply, Fin.sum_univ_succ]
  rw [normalizedKernel, radial hν hS hp hQ hz, hr, inv_pow, Real.sq_sqrt hu.le,
    inv_mul_cancel₀ hu.ne']

theorem normalized_twoPoint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1)
    (hs : Scales Q Δ) : UnitTwoPoint (normalizedKernel Q) Δ := by
  intro i j x y hxy
  rw [normalizedKernel, pair_line hν hS hp hQ i j hxy,
    line_of_scales hν hS hp hQ hs _ (radius_pos (sub_ne_zero.mpr hxy)), inv_pow,
    Real.sq_sqrt hu.le, mul_ite, inv_mul_cancel_left₀ hu.ne', mul_zero]
  rfl

theorem normalized_conformal (h : Conformal (Magnetic.kernel Q) Δ) :
    Conformal (normalizedKernel Q) Δ := by
  intro n l x hx
  obtain ⟨hs, hi⟩ := h n l x hx
  constructor
  · intro A b r hA hr
    rw [normalizedKernel, normalizedKernel, hs A b r hA hr, mul_left_comm]
  · intro hz
    rw [normalizedKernel, normalizedKernel, hi hz, mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
