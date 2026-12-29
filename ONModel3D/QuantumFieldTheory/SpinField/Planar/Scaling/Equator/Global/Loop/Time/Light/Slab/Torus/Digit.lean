module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Angle.Rotation
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Null

/-! The angle digits are locally constant away from the dyadic cuts,
which a one-site Gibbs resampling avoids almost surely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus

open Filter MeasureTheory Set Real StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (coordinate digit)
open scoped Topology

theorem digit_locally_constant (k : ℕ) (z : Spin 2)
    (hz : ∀ n : ℕ, (2:ℝ)^(k+1)*coordinate z ≠ n) :
    ∀ᶠ u in 𝓝 z, digit k u = digit k z := by
  let c : ℝ := 2^(k+1)
  have hs : (XY.point z : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_,Circle.coe_ne_zero _⟩
    intro he
    exact hz 0 (by simp [coordinate,he])
  have hp : Continuous (fun u : Spin 2 => (XY.point u : ℂ)) :=
    continuous_subtypeVal.comp XY.point.continuous
  have harg : ContinuousAt (fun u : Spin 2 => Complex.arg (XY.point u : ℂ)) z :=
    (Complex.continuousAt_arg hs).comp_of_eq hp.continuousAt rfl
  have hc : ContinuousAt (fun u : Spin 2 => c*coordinate u) z :=
    ((continuousAt_const.sub harg).div_const _).const_mul _
  let n := ⌊c*coordinate z⌋₊
  have h₀ (u : Spin 2) : 0 ≤ c*coordinate u :=
    mul_nonneg (pow_nonneg (by norm_num) _) (Equator.Plane.Angle.unit u).1
  have h₁ : (n:ℝ) < c*coordinate z := lt_of_le_of_ne (Nat.floor_le (h₀ z)) (hz n).symm
  have h₂ : c*coordinate z < (n:ℝ)+1 := by
    simpa only [n] using Nat.lt_floor_add_one (c*coordinate z)
  filter_upwards [hc (isOpen_Ioo.mem_nhds ⟨h₁,h₂⟩)] with u hu
  have he : ⌊c*coordinate u⌋₊ = n := (Nat.floor_eq_iff (h₀ u)).mpr ⟨hu.1.le,hu.2⟩
  change decide (⌊c*coordinate u⌋₊ % 2 = 1) = decide (n % 2 = 1)
  rw [he]

theorem ae_off_grid {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∀ᵐ σ ∂ν.toMeasure, ∀ (x : Site) (k n : ℕ), (2:ℝ)^(k+1)*coordinate (σ x) ≠ n := by
  simp only [ae_all_iff]
  intro x k n
  let c : ℝ := 2^(k+1)
  let q := Circle.exp (π-2*π*((n:ℝ)/c))
  filter_upwards [XY.ae_square_ne (free_isGibbs hν) x (fun _ => q^2) continuous_const (by intros; rfl)]
    with σ hσ
  intro h
  have hc : 0 < c := by unfold c; positivity
  have hq : coordinate (σ x) = (n:ℝ)/c := (eq_div_iff hc.ne').mpr (mul_comm _ c ▸ h)
  apply hσ
  exact congrArg (fun a : Circle => a^2) (by rw [← Equator.Plane.Angle.recover (σ x),hq])

theorem ae_digit_locally_constant {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∀ᵐ σ ∂ν.toMeasure, ∀ (x : Site) (k : ℕ), ∀ᶠ τ in 𝓝 σ, digit k (τ x) = digit k (σ x) := by
  filter_upwards [ae_off_grid hν] with σ hs
  intro x k
  exact (continuous_apply x).continuousAt.eventually (digit_locally_constant k (σ x) (hs x k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus
end
