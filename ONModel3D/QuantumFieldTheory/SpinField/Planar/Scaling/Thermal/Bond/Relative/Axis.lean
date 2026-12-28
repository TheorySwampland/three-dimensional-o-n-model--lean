module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read

/-! Read the magnetic axis and the heat pair on one realization.
An arbitrary positive change of field unit cancels from the moving
axial ratio. On the diagonal the limit instead identifies that unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos)
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Crossing (Spectrum)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u v : ℕ → ℕ}
    {f : RealTest} {hup : ∀ i, 0 < u i} {Δ e a : ℝ} {μ : Spectrum}

/-- The positive magnetic denominator used by the probe. At a vanishing
mesh it is exactly the raw standard deviation. -/
def b (ν : State) (S : LatticeFamily) (f : RealTest) (n : ℕ) : ℝ :=
  if hn : 0 < n then (probeUnit ν S f (reciprocal n hn)).val⁻¹ else 1

theorem b_pos (ν : State) (S : LatticeFamily) (f : RealTest) (n : ℕ) :
    0 < b ν S f n := by
  unfold b
  split
  · exact inv_pos.mpr (probeUnit ν S f _).property
  · exact zero_lt_one

theorem b_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, b ν S f n = probeNorm ν S f (reciprocal n hn) := by
  obtain ⟨δ,hδ⟩ := eventually_atBot.mp (probe_pos hν hS hf)
  have ht := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_le_const δ.property] with n hn hn'
  have hp := hδ (reciprocal n hn') hn
  rw [b, dite_eq_left hn', probeUnit, dite_eq_left hp, inv_inv]

theorem Radial.probe_kernel (d : Radial Q Δ μ) {n : ℕ} (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) :
    Equator.Magnetic.kernel Q n l x = d.K n l x / d.unit.val ^ n := by
  have ht := (FirstZero.Ball.word_limit d.moments d.separated l hx
    Rotation.radius_tendsto (Rotation.probes_bump x)).div_const (d.unit.val ^ n)
  simp only [Equator.Magnetic.kernel, ite_eq_left hx]
  refine Tendsto.limUnder_eq (ht.congr fun i => ?_)
  rw [FirstZero.Ball.RealWord, mixedMoment_map_smul,
    mul_div_cancel_left₀ _ (pow_pos d.unit.property _).ne']
  rfl

theorem Radial.line (d : Radial Q Δ μ) (ha : 0 < a) :
    Equator.Rigid.line Q a = a ^ (-2*Δ) / d.unit.val ^ 2 := by
  have hr : radius (axisPoint a - 0) = a := by
    simp [axisPoint,radius,Pi.single_apply,Real.sqrt_sq ha.le]
  have hi : Function.Injective (![axisPoint a,0] : Config 2 2) :=
    Matrix.injective_pair_iff_ne.mpr (axis_ne ha)
  erw [Equator.Rigid.line,d.probe_kernel (n := 2) _ hi,
    Crossing.pair_of_axis d.conformal d.axis (axis_ne ha),Collision.powerKernel,hr]

theorem Radial.axis_limit (d : Radial Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : StrictMono u)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (ha : 0 < a)
    (hv : Tendsto (fun i => (v i : ℝ) / u i) atTop (𝓝 a)) :
    Tendsto (fun i => axial ν (v i) / b ν S f (u i) ^ 2) atTop
      (𝓝 (2 * (a ^ (-2*Δ) / d.unit.val ^ 2))) := by
  have ht := Equator.Rigid.tendsto_axial hν hS hf hup hu.tendsto_atTop hc ha hv
  rw [d.line ha] at ht
  refine ht.congr fun i => ?_
  rw [Equator.Rigid.factor, b, dite_eq_left (hup i), inv_pow, div_inv_eq_mul, mul_comm]

theorem Radial.calibration (d : Radial Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : StrictMono u)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) :
    Tendsto (fun i => axial ν (u i) / b ν S f (u i) ^ 2) atTop
      (𝓝 (2 * (1 / d.unit.val ^ 2))) := by
  have ht : Tendsto (fun i => (u i : ℝ) / u i) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun i => (div_self (Nat.cast_pos.mpr (hup i)).ne').symm
  simpa only [Real.one_rpow] using d.axis_limit hν hS hf hu hc zero_lt_one ht

theorem Detected.axial_ratio (h : Detected Q Δ e) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : StrictMono u)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (ha : 0 < a)
    (hv : Tendsto (fun i => (v i : ℝ) / u i) atTop (𝓝 a)) :
    Tendsto (fun i => axial ν (v i) / axial ν (u i)) atTop (𝓝 (a ^ (-2*Δ))) := by
  obtain ⟨_,_,⟨d⟩,_⟩ := h
  have hu' : 0 < d.unit.val := d.unit.property
  have ht := (d.axis_limit hν hS hf hu hc ha hv).div
    (d.calibration hν hS hf hu hc) (by positivity)
  rw [mul_div_mul_left _ _ two_ne_zero,div_div_div_cancel_right₀ (pow_pos hu' _).ne',
    div_one] at ht
  exact ht.congr fun i => div_div_div_cancel_right₀ (sq_pos_of_pos (b_pos ν S f _)).ne' _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
