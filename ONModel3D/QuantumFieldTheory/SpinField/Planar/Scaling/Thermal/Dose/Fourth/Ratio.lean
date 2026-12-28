module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Limit

/-! The two true axial denominators are read along the same
realization of the critical field. The resulting fourth harmonic
decays at least as the fourth power of the magnetic dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Exclusion
open NonGaussian.Threshold (axial free_at_chi betaChi_pos)
open Ring.Endpoint (spin angles)
open Ring.Lattice (graph state)
open scoped Topology

local notation "μ" => XY.freeState betaChi

def axis (t : ℝ) (n : ℕ) := axial μ ⌊t * n⌋₊ / axial μ n

def factor (Δ : ℝ) : ℝ := 7^6 * ((1:ℝ)/4)^(-2*Δ)

theorem ratio_eq (t : ℝ) (n : ℕ) :
    ratio t n = 7^6 * axis (1/4) n / Real.sqrt (axis t n) := by
  have he : 0 < axial μ n := free_axial_pos betaChi_pos _
  have ht' : 0 < axial μ ⌊t * n⌋₊ := free_axial_pos betaChi_pos _
  rw [ratio,axis,axis,amplitude,amplitude,one_mul,Nat.floor_natCast,Real.sqrt_div ht'.le]
  calc
    _ = 7^6 * (axial μ ⌊(1:ℝ)/4*n⌋₊ / Real.sqrt (axial μ n)^2) /
          (Real.sqrt (axial μ ⌊t * n⌋₊) / Real.sqrt (axial μ n)) := by field_simp
    _ = _ := by rw [Real.sq_sqrt he.le]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {u : ℕ → ℕ} {hp : ∀ i, 0 < u i}
  {Q : FieldLaw 2} {Δ e t : ℝ}

theorem axis_limit (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : StrictMono u)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f)
      (reciprocal (u i) (hp i))) atTop (𝓝 Q))
    (hd : Bond.Detected Q Δ e) (ht : 0 < t) :
    Tendsto (fun i => axis t (u i)) atTop (𝓝 (t^(-2*Δ))) := by
  have he := free_unique hν free_at_chi
  subst ν
  exact hd.axial_ratio free_at_chi hS hf hu hc ht
    ((tendsto_nat_floor_mul_div_atTop ht.le).comp
      (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop))

theorem ratio_limit (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : StrictMono u)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f)
      (reciprocal (u i) (hp i))) atTop (𝓝 Q))
    (hd : Bond.Detected Q Δ e) (ht : 0 < t) :
    Tendsto (fun i => ratio t (u i)) atTop (𝓝 (factor Δ * t^Δ)) := by
  have h₁ := axis_limit hν hS hf hu hc hd (by norm_num : (0:ℝ) < 1/4)
  have h₂ := (axis_limit hν hS hf hu hc hd ht).sqrt
  rw [show -2*Δ = -Δ * ((2:ℕ):ℝ) by push_cast; ring,
    Real.rpow_mul_natCast ht.le,Real.sqrt_sq (by positivity),Real.rpow_neg ht.le] at h₂
  have he := (h₁.const_mul (7^6)).div h₂ (by positivity)
  rw [div_inv_eq_mul] at he
  exact he.congr fun i => (ratio_eq t (u i)).symm

theorem bound (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : StrictMono u)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f)
      (reciprocal (u i) (hp i))) atTop (𝓝 Q))
    (hd : Bond.Detected Q Δ e) :
    ∃ C > (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ 1/8 → ∀ᶠ i in atTop,
      24 * ratio t (u i) ^ 4 ≤ C * t^(4*Δ) ∧
      2 ≤ ⌊t * u i⌋₊ ∧ 2 ≤ u i := by
  have hf' : 0 < factor Δ := by unfold factor; positivity
  refine ⟨2 * (24 * factor Δ ^ 4),by positivity,fun t ht _ => ?_⟩
  have hlim := ((ratio_limit hν hS hf hu hc hd ht).pow 4).const_mul 24
  rw [mul_pow,← Real.rpow_mul_natCast ht.le,show Δ*((4:ℕ):ℝ) = 4*Δ by push_cast; ring,
    ← mul_assoc] at hlim
  have hh : 24 * factor Δ^4 * t^(4*Δ) < 2 * (24 * factor Δ^4) * t^(4*Δ) := by
    rw [mul_assoc 2]
    exact lt_two_mul_self (by positivity)
  exact (hlim.eventually_le_const hh).and
    (((tendsto_nat_floor_mul_atTop _ ht).comp hu.tendsto_atTop).eventually_ge_atTop 2 |>.and
      (hu.tendsto_atTop.eventually_ge_atTop 2))

theorem annulus {t : ℝ} {n : ℕ} (K R : ℕ) {b : ℝ} (hb : b ∈ Set.Icc 0 betaChi)
    (ht : 0 < t) (ht' : t ≤ 1/8) (hs : 2 ≤ ⌊t * n⌋₊) (hn : 2 ≤ n) :
    pairing id (state K R b) t n ≤ 24 * ratio t n ^ 4 := by
  refine le_of_tendsto (Ring.Lattice.tendsto_pairing K R hb.1 t n) ?_
  filter_upwards [eventually_ge_atTop (sites t n),eventually_ge_atTop (sites 1 n)]
    with Λ hi ho
  exact finite K R hb.1 hb.2 ht ht' hs hn hi ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth
end
