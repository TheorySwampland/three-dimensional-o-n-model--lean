module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Radial

/-! A moving-temperature conformal law has no internal-invariant
radial vector of energy one. The proof uses only the two-group
comparison on the original rows and the strict magnetic exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Critical Critical.Interaction Filter QFTInfra.Foundation QFTInfra.CFT
open Stress (magneticExtension)
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open scoped InnerProductSpace Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {Δ : ℝ} {n m : ℕ}
    {x : Config 2 n} {y : Config 2 m}

theorem stationary_kernel (hS : IsRawField S) (hQ : Q ∈ family S) (hs : Scales Q Δ)
    (hΔ : 1/2 < Δ) (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    (hn : _root_.Even n) (hx : Function.Injective x) (hy : Function.Injective (Fin.cons 0 y)) :
    StationaryTerm 1 (fun r => r^((n:ℝ)*Δ) *
      componentKernel Q (m+n) (Fin.append k l) (Fin.append y (r • x))) := by
  obtain ⟨B,hB⟩ := kernel_bound hS hQ hs (by linarith only [hΔ]) l k hn hx hy
  obtain ⟨_,_,_,h⟩ := hQ
  obtain ⟨_,_,_,_,_,sim,_⟩ := h.canonical hS hs
  refine ⟨componentKernel Q n l x * componentKernel Q m k y,?_⟩
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : 0 < 2 * Δ - 1 := by linarith only [hΔ]
  have ht := (hi.rpow_const (Or.inr hp.le)).const_mul B
  rw [Real.zero_rpow hp.ne',mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hB,self_mem_nhdsWithin] with r hb hr
  change 0 < r at hr
  have he : componentKernel Q n l (r • x) = r ^ (-(n:ℝ)*Δ) * componentKernel Q n l x := by
    simpa only [Matrix.one_mulVec,add_zero] using! sim n l x hx 1 0 r (by simp) hr
  have hz : r^((n:ℝ)*Δ) * componentKernel Q n l (r • x) = componentKernel Q n l x := by
    rw [he,← mul_assoc,← Real.rpow_add hr,neg_mul,add_neg_cancel,Real.rpow_zero,one_mul]
  rw [covariance,mul_sub,← mul_assoc,hz] at hb
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr _)]
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hr _).le).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add hr,sub_eq_add_neg,add_comm]

theorem stationary (hS : IsRawField S) (hQ : Q ∈ family S) (hs : Scales Q Δ)
    (hΔ : 1/2 < Δ) (hc : Conformal (componentKernel Q) Δ)
    (a : Word) (ha : _root_.Even a.length) :
    StationaryTerm 1 (fun r => ⟪vector (magneticExtension (componentKernel Q)) Δ a,
      Stress.Insertion.Radial.flow (magneticExtension (componentKernel Q)) Δ r
        (vector (magneticExtension (componentKernel Q)) Δ a)⟫_ℝ) := by
  have d := Infrared.Sphere.geometry hS hQ hs (by linarith only [hΔ]) hc
  have he := stationary_kernel hS hQ hs hΔ a.label a.label ha a.distinct (Layer.centered_outer a)
  refine (he.const_mul (a.scale Δ)⁻¹).congr ?_
  filter_upwards [Layer.eventually_unit] with r hr
  have hi := Layer.normalized_read d.conformal d.bounded a a hr
  rw [Layer.normalized,smul_apply,real_inner_smul_right,sub_mul,one_mul,
    Real.rpow_sub hr.1,div_eq_mul_inv] at hi
  apply mul_left_cancel₀ (inv_ne_zero (Real.rpow_pos_of_pos hr.1 Δ).ne')
  rw [hi]
  change _ = _ * (_ * componentKernel Q _ _ (Fin.append a.outer (r • a.point)))
  ring

theorem gap (hS : IsRawField S) (hQ : Q ∈ family S) (hs : Scales Q Δ)
    (hΔ : 1/2 < Δ) (hc : Conformal (componentKernel Q) Δ)
    {v : Space (magneticExtension (componentKernel Q)) Δ}
    (hv : Eigen (magneticExtension (componentKernel Q)) Δ 1 v) (hi : Mirror.Internal v) :
    v = 0 := by
  have d := Infrared.Sphere.geometry hS hQ hs (by linarith only [hΔ]) hc
  exact one_zero d.conformal d.bounded (stationary hS hQ hs hΔ hc) hv hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
