module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Mesh
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.History
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Ratio
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Sign

/-! The first scalar exponent is read from the actual prediction
norms. All fixed multiples are evaluated on the same integer sequence.
The observation radius is one quarter of the reciprocal lattice index. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter MeasureTheory QuantumFieldTheory.SpinField Critical Critical.Interaction
open Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Dose.Recovery (candidate)
open Bond (State Observable width)
open Projection (mesh dyadic D)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u N s k : ℕ → ℕ} {X : ℕ → Observable} {ρ e : ℝ}

theorem positive_ratio (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hρ : 0 < ρ) (hr : ρ < 3)
    (ha : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
      ∃ M > (0:ℝ), Compact.Input ν p u s X ρ M)
    (hs : ∀ j, Unit.Scalar (X j))
    (hc : ∀ j, ∫ σ, X j σ ∂ν.toMeasure = 0)
    (hp : ∀ j, Synchronous.Positive (X j)) (a : ℝ) (ha' : 0 < a) :
    Tendsto (fun j => D ν (X j) (width a (u j)) / D ν (X j) (width 1 (u j)))
      atTop (𝓝 (a^(-candidate f Q))) := by
  rw [tendsto_iff_ultrafilter]
  intro p hk
  obtain ⟨_,_,hi⟩ := ha p hk
  simp only [Projection.D_eq_DX hν]
  refine Unit.ratio hν hS hf hQ h hk hρ hr hi (.of_forall hs) (.of_forall hc) ?_ a ha'
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  exact .of_forall fun j _ hB => Small.pair_nonpos NonGaussian.Threshold.betaChi_pos.le (hp j) hB

private theorem dyadic_power (e : ℝ) (m : ℕ) :
    ((2:ℝ)^m)^(-e) = (((2:ℝ)^e)^m)⁻¹ := by
  rw [Real.rpow_neg (by positivity),← Real.rpow_natCast_mul zero_le_two,
    mul_comm (m:ℝ) e,Real.rpow_mul_natCast zero_le_two]

theorem dyadic_ratios (hk : Tendsto k atTop atTop)
    (h : ∀ a : ℝ, 0 < a → Tendsto (fun j =>
      D ν (X j) (width a (mesh N k j)) / D ν (X j) (width 1 (mesh N k j)))
      atTop (𝓝 (a^(-e)))) :
    Ratios (dyadic ν N X) k ((2:ℝ)^e) := by
  constructor
  · intro m
    have hl := h (((2:ℝ)^m)⁻¹) (by positivity)
    rw [Real.inv_rpow (by positivity),dyadic_power,inv_inv] at hl
    refine hl.congr' ?_
    filter_upwards [hk.eventually_ge_atTop m] with j hj
    exact (Projection.inward_mesh ν N k X hj).symm
  intro m
  have hl := h ((2:ℝ)^m) (by positivity)
  rw [dyadic_power] at hl
  refine hl.congr fun j => ?_
  rw [Projection.width_scaled,Projection.width_mesh,← mul_assoc,
    mul_comm ((2:ℝ)^m),← pow_add]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
