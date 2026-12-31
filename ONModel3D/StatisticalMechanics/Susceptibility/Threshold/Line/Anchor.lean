module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Signed
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Ratio
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Sign

/-! The positive reference fixes both the direction and the exponent.
Its one-step ratio is taken along the same ultrafilter as the signed
limit, so the dimension belongs to this limiting primary law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Filter MeasureTheory QuantumFieldTheory.SpinField Synchronous
open Critical Critical.Interaction Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system)
open Bond (State width)
open Bond.Single.Barrier.Compact (StrongOn)
open Bond.Single.Barrier.Compact.Variable (source)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open Dose.Recovery (candidate)
open Infrared.Correlation (tick tick_unit)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {N i k u r : ℕ → ℕ} {p : Ultrafilter ℕ} {X U : ℕ → Reading}
    {b ρ M : ℝ}

private theorem sign (hν : IsFreeBoundaryState betaChi ν)
    (hp : ∀ᶠ j in p, Positive (X j)) :
    ∀ᶠ j in p, ∀ B : Angular.Lattice.DoubleAngle, Dose.Neutral.Replica.Square B →
      Infrared.Moving.Copy.pair ν (X j) B ≤ 0 := by
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  exact hp.mono fun _ h _ hB => Small.pair_nonpos NonGaussian.Threshold.betaChi_pos.le h hB

theorem anchor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3)
    (ha : Compact.Input ν p u r X ρ M)
    (hs : ∀ᶠ j in p, Unit.Scalar (X j))
    (hc : ∀ᶠ j in p, E ν (X j) = 0)
    (hp : ∀ᶠ j in p, Positive (X j))
    (g : Dose.Leg.Geometry (normalizedKernel Q) (dimension f Q)) :
    candidate f Q ≤ ρ ∧ ∃ v : Bond.Magnetic Q,
      Wall.Read.Realization Q (dimension f Q) ρ v (Unit.epsilon g (candidate f Q)) ∧
      StrongOn hS f h.pos p (fun j => source ν (u j) (X j)) v :=
  Unit.identify hν hS hf hQ h hk hρ hr ha hs hc (sign hν hp) g

theorem ratio_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f (Projection.mesh (N ∘ i) k) Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3)
    (ha : Compact.Input ν p (Projection.mesh (N ∘ i) k) r (U ∘ i) ρ M)
    (hs : ∀ᶠ j in p, Unit.Scalar (U (i j)))
    (hc : ∀ᶠ j in p, E ν (U (i j)) = 0)
    (hp : ∀ᶠ j in p, Positive (U (i j)))
    (ht : Tendsto k atTop atTop) (hb : Ratios (grid ν N U) i k b) :
    b = (2:ℝ)^(candidate f Q) := by
  have h₁ := (hb 1).mono_left hk
  have h₂ := Unit.ratio hν hS hf hQ h hk hρ hr ha hs hc (sign hν hp) (tick 1) (tick_unit 1).1
  rw [pow_one] at h₁
  rw [tick,pow_one,Real.inv_rpow zero_le_two,Real.rpow_neg zero_le_two,inv_inv] at h₂
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [(ht.mono_left hk).eventually_ge_atTop 1] with j hj
  have he := grid_width N i k (j := j) hj
  rw [tick,pow_one] at he
  rw [← Projection.D_eq_DX hν,← Projection.D_eq_DX hν,he,Projection.width_mesh]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
