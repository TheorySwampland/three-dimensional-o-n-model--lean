module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Axis
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Cancel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A fixed integer magnification in the axial normalization. The
spatially odd sector has the extra inverse power of that magnification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin

open QuantumFieldTheory.SpinField Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Geometry
open Planar.Stress.Shear.Net.Window (Atom)
open scoped Topology
open Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall.Read (gain observation)
open Equator.Rigid.Special (primaryLaws)
open Equator.Law (dimension)
open Planar.Recovery.Layer.Match.Sphere (unit)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {u s : ℕ → ℕ}
    {Q : FieldLaw 2} {z : Point 2} {r : ℝ}

theorem weight (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hu : ∀ i, u i = 2*s i) (b : Bool) (K : ℕ) (hK : 0 < K) :
    Tendsto (fun i => Direction.weight ν b (s i) (K*s i)) atTop
      (𝓝 ((K:ℝ)^(-Vector.degree (dimension f Q) b))) := by
  have hp (i) : 0 < (s i:ℝ) := by
    have hi := h.pos i
    have hj := hu i
    exact Nat.cast_pos.mpr (by omega)
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν Planar.Current.bounded_twist
  have h₁ := hg.unit hν hS hf hQ.1
  have hs := (Equator.Rigid.Special.Radial.primary_dimension hν hS hf hQ).1
  let Δ := dimension f Q
  have hlim (k : ℕ) (hk : 0 < k) :
      Tendsto (fun i => Equator.Rigid.factor ν S f (u i) (h.pos i) * axial ν (k*s i)) atTop
        (𝓝 (2 * (Equator.Rigid.line Q 1 * ((k:ℝ)/2)^(-2*Δ)))) := by
    have hratio : Tendsto (fun i => ((k*s i:ℕ):ℝ) / u i) atTop (𝓝 ((k:ℝ)/2)) := by
      refine tendsto_const_nhds.congr fun i => ?_
      rw [hu i,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
      rw [mul_div_mul_right _ _ (hp i).ne']
    have ht := Equator.Rigid.tendsto_axial hν hS hf h.pos h.strict.tendsto_atTop
      h.limit.1 (half_pos (Nat.cast_pos.mpr hk)) hratio
    rwa [Equator.Rigid.line_of_scales hν hS hf h.cluster hs _ (by positivity)] at ht
  have h₀ := hlim 1 one_pos
  simp only [one_mul,Nat.cast_one] at h₀
  have ht := (hlim K hK).div h₀ (by positivity)
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  rw [mul_div_mul_left _ _ two_ne_zero,mul_div_mul_left _ _ h₁.ne',
    ← Real.div_rpow (by positivity) (by positivity),div_div_div_cancel_right₀ two_ne_zero,
    div_one] at ht
  have hw : Tendsto (fun i => Real.sqrt (axial ν (K*s i)) / Real.sqrt (axial ν (s i)))
      atTop (𝓝 ((K:ℝ)^(-Δ))) := by
    have hw' := ht.sqrt
    rw [show -2*Δ = -Δ * ↑(2:ℕ) by push_cast; ring,Real.rpow_mul_natCast hK'.le,
      Real.sqrt_sq (Real.rpow_nonneg hK'.le _)] at hw'
    refine hw'.congr fun i => ?_
    rw [Pi.div_apply,mul_div_mul_left _ _ (show Equator.Rigid.factor ν S f (u i) (h.pos i) ≠ 0 from
      (pow_pos (probeUnit ν S f _).property 2).ne'),
      Real.sqrt_div (NonGaussian.Threshold.axial_nonneg hν _)]
  cases b
  · simpa only [Direction.weight,Bool.false_eq_true,ite_false,one_mul,Vector.degree] using hw
  have hl := hw.const_mul (K:ℝ)⁻¹
  rw [← Real.rpow_neg_one,← Real.rpow_add hK',show -1 + -Δ = -(Δ+1) by ring] at hl
  refine hl.congr fun i => ?_
  rw [Direction.weight,ite_eq_left rfl,Real.rpow_neg_one,Nat.cast_mul,mul_comm (K:ℝ),div_mul_eq_div_div,
    div_self (hp i).ne',one_div]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin
end
