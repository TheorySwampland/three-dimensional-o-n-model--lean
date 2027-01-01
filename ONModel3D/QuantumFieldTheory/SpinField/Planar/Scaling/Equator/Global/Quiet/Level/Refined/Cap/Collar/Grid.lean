module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Collar.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Supply.Physical
import Mathlib.Tactic.Positivity

/-! On the physical grid all rounded collars have one disk preparation bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar


open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (Realization future)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open UniqueCFT.Modular.Inclusion (Kinematics)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

open Planar.Recovery.Plane (space past halfSpace recordSpace)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric Set
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Sector (DiskLaw)

theorem grid {c Δ T : ℝ} (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    (hD : DiskLaw P₀) (hY : Rays P₀) (hC : Corner.Circles P₀)
    (hunit : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hT : 1 ≤ T)
    (h₀ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hw : MemLp (fun w => Real.exp ((T • Sphere.half hunit : Lp ℝ 2 Q.toMeasure) w))
      2 Q.toMeasure) :
    Passage.SphereLimit P₀ (fun n => j₀ (source hunit hΔ hg (zero_lt_one.trans_le hT) n)) (j₀ (fieldSource hw)) := by
  have href := Disk.physical_reflections r hν hS ha hl hn hu hv ht he hp hd hc K hD hY hC
  have hf := Upper.spherical (3-Δ) ((zero_lt_one.trans_le hT)).le
  have hread := spherical_reads hunit h₀ ((zero_lt_one.trans_le hT)).le
  have hk := zero_lt_one.trans_le (hread.one_le hν hS ha hl hn hΔ hg hf hw)
  have ht' := ((j₀).continuous.tendsto _).comp (limit hunit hΔ hg (zero_lt_one.trans_le hT) h₀ hk)
  constructor
  · intro R hR
    refine ⟨diskCost Δ R * T^4,((j₀).norm_map _).trans (fieldSource_norm hw hk),?_,
      mul_nonneg (diskCost_pos ..).le (by positivity),ht',?_,?_⟩
    · intro n
      exact ((j₀).norm_map _).trans (fieldSource_norm (finite hunit hΔ hg (zero_lt_one.trans_le hT) n) (zero_lt_one.trans_le
        ((reads hunit ((zero_lt_one.trans_le hT)).le n).one_le hν hS ha hl hn hΔ hg (upper ((zero_lt_one.trans_le hT)).le (3-Δ) n) (finite hunit hΔ hg (zero_lt_one.trans_le hT) n))))
    · exact physical_disk r hν hS ha hl hn hu hv ht he hp hQ K href.covers hΔ hg hf hT hread hw hR
    intro n
    exact physical_disk r hν hS ha hl hn hu hv ht he hp hQ K href.covers hΔ hg
      (upper ((zero_lt_one.trans_le hT)).le (3-Δ) n) hT (reads hunit ((zero_lt_one.trans_le hT)).le n) (finite hunit hΔ hg (zero_lt_one.trans_le hT) n) hR
  intro w s hs h
  obtain ⟨v,hv',hj,hg'⟩ := href w hs
  have hY (n : ℕ) : v ((fun n => j₀ (source hunit hΔ hg (zero_lt_one.trans_le hT) n)) n) = (fun n => j₀ (source hunit hΔ hg (zero_lt_one.trans_le hT) n)) n := by
    change v (j₀ _) = j₀ _
    rw [hj,circle hd hc (Planar.Recovery.Plane.common hν hS ha hl hn) hunit hΔ hg (zero_lt_one.trans_le hT) n w hs h]
  refine ⟨v,hv',?_,hY,hg'⟩
  exact tendsto_nhds_unique_of_eventuallyEq ((v.continuous.tendsto _).comp ht') ht'
    (.of_forall hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar
end
