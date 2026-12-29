module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Kernel.Shell

/-! # The moving readings on the original realizing sequence

The unit power and the magnetic conformal power cancel at every
positive physical radius. All bounds can therefore use one compact
region before taking any dyadic tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Kernel

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry (radius_smul continuous_radius)
open Equator.Rigid (Measured normalizedKernel line)
open Equator.Law (dimension)
open scoped Topology


open Collision
variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {m : ℕ} {δ L : ℝ}

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q)

theorem cluster (h : Realizes ν S f u Q) : Q ∈ clusterLaws ν S f :=
  ⟨_,vanishing_reciprocal h.strict h.pos,h.limit.1⟩

theorem positive (hh : 0 < gain Q) : 0 < line Q 1 :=
  Real.sqrt_pos.mp (inv_pos.mp hh)

include hν hS hf hw h hh

/-- Read a single component along an arbitrarily moving mesh sample.
The limiting reading is on the normalized compact set itself. -/
theorem component (s : Spacing) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (l : Fin m → Fin 2) {y : Config 2 m} (hy : Function.Injective y) {x : ℕ → Fin m → Site}
    (hx : Tendsto (fun i => normalize s
      (Stress.position (reciprocal (u (k i)) (h.pos _)) ∘ x i)) atTop (𝓝 y)) :
    Tendsto (fun i =>
      ((scale ν S f Q hh (reciprocal (u (k i)) (h.pos _))).val * s.val ^ dimension f Q)^m *
        spinMoment ν l (x i)) atTop (𝓝 (normalizedKernel Q m l y)) := by
  have hx' := hx.const_smul s.val
  simp only [normalize, smul_inv_smul₀ s.property.ne'] at hx'
  have hm := Equator.Magnetic.tendsto hν hS hf
    ((vanishing_reciprocal h.strict h.pos).comp hk)
    (h.limit.1.comp hk) l (by
      intro i j he
      exact hy (smul_right_injective _ s.property.ne' he)) hx'
  have he := ((hw.primary hν hS hf (cluster h)).2.2 m l y hy).1 1 0 _ (by simp) s.property
  simp only [Matrix.one_mulVec,add_zero] at he
  have hp : (s.val ^ dimension f Q)^m * s.val ^ (-(m:ℝ) * dimension f Q) = 1 := by
    rw [← Real.rpow_mul_natCast s.property.le, ← Real.rpow_add s.property,neg_mul,
      mul_comm (dimension _ _),add_neg_cancel,Real.rpow_zero]
  change Equator.Magnetic.kernel Q m l (s.val • y) = _ at he
  rw [he] at hm
  have hw' := hm.const_mul (gain Q ^ m * (s.val ^ dimension f Q)^m)
  rw [← mul_assoc,mul_assoc (gain Q ^ m),hp,mul_one] at hw'
  refine hw'.congr fun i => ?_
  change _ = (gain Q * (probeUnit ν S f _).val * _ )^m * _
  ring

omit hw hh in
theorem continuous_component (hδ : 0 < δ) (l : Fin m → Fin 2) :
    ContinuousOn (normalizedKernel Q m l) (region m δ L) := by
  obtain ⟨_,_,_,_,ha⟩ := Equator.Magnetic.reconstructs hν hS hf (cluster h)
  intro x hx
  exact (continuousAt_const.mul
    (ha m l x (injective hδ hx)).continuousAt).continuousWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Kernel
end
