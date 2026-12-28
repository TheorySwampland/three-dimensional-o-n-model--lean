module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
import NonzeroQFT.AngularVolume

/-! Recovery of the absolute probe-normalized law from local readings
in the axial unit. The integrated covariance recovers the omitted
constant even when the two underlying laws have different exponents. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open FirstZero.Ball (integrate)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    {η b c : ℝ} (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p) (hQ : Q ∈ clusterLaws ν S p)

include hg hν hS hp hP hQ

theorem Growth.eq_of_scaled (hb : 0 < b) (hc : 0 < c)
    (h : ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2,
      ∃ x : Config 2 n, Function.Injective x ∧
        ∀ᶠ y in 𝓝 x, b ^ n * Magnetic.kernel P n l y = c ^ n * Magnetic.kernel Q n l y) :
    b = c ∧ P = Q := by
  have he := kernel_eq_of_even hν hS hp hP hQ h
  have hu := (hg.variance hν hS hp hP p).symm.trans (cluster_unit hν hS hp hP).2
  have hv := (hg.variance hν hS hp hQ p).symm.trans (cluster_unit hν hS hp hQ).2
  have hz : b ^ 2 * integrate (Magnetic.kernel P 2 ![0, 0]) (fun _ => p) =
      c ^ 2 * integrate (Magnetic.kernel Q 2 ![0, 0]) (fun _ => p) := by
    rw [integrate, integrate, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_injective_config 2] with x hx
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg (· * ∏ i, p (x i)) (he 2 ![0, 0] x hx)
  rw [hu, hv, mul_one, mul_one] at hz
  obtain rfl := (sq_eq_sq₀ hb.le hc.le).mp hz
  exact ⟨rfl, Magnetic.eq_of_kernel hν hS hp hP hQ fun k l x hx =>
    mul_left_cancel₀ (pow_ne_zero _ hb.ne') (he k l x hx)⟩

theorem Growth.eq_of_normalized
    (h : ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2,
      ∃ x : Config 2 n, Function.Injective x ∧
        normalizedKernel P n l =ᶠ[𝓝 x] normalizedKernel Q n l) : P = Q :=
  (hg.eq_of_scaled hν hS hp hP hQ
    (inv_pos.mpr (Real.sqrt_pos.mpr (hg.unit hν hS hp hP)))
    (inv_pos.mpr (Real.sqrt_pos.mpr (hg.unit hν hS hp hQ))) h).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
