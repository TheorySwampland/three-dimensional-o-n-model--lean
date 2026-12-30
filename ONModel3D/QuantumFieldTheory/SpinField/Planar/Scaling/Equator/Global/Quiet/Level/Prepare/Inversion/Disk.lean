module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Half.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Inversion.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Inversion.Conjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Hemisphere
import Mathlib.Tactic.Linarith

/-! Preparation in the exterior of a disk. For each fixed disk the
error grows at most as the fourth power of the source strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical.Interaction (Scales)
open Critical Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (Realization future past halfSpace recordSpace)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology

def diskCost (Δ R : ℝ) : ℝ :=
  prepareCost Δ * (Inversion.increase (Disk.pole R) (Real.sqrt 2 * R) (3-Δ))^4

theorem diskCost_pos (Δ R : ℝ) : 0 < diskCost Δ R :=
  mul_pos (prepareCost_pos Δ) (pow_pos (zero_lt_one.trans_le (Inversion.one_le_increase _ _ _)) _)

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

theorem physical_disk (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    {c Δ A R : ℝ} {F : Point 2 → ℝ} {X : Lp ℝ 2 Q.toMeasure}
    {hc : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {hd : Scales Q Δ} {hs : Stress.ConformalLaw Q Δ}
    {hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q}
    (hcov : Disk.Covers hd hs hm P₀ j₀)
    (hΔ : Δ ∈ Set.Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (h : Upper (3-Δ) A F) (hA : 1 ≤ A) (hX : DensityReads hc (future.indicator F) X)
    (hx : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure) (hR : 0 < R) :
    Prepares (planeNet (P₀).net (Metric.ball 0 R)) (P₀).vacuum (j₀ (fieldSource hx))
      (diskCost Δ R * A^4) := by
  let w := Disk.pole R
  let b := Real.sqrt 2 * R
  have hb : 0 < b := Disk.circle_pos hR
  have hA' := zero_le_one.trans hA
  have hg := Inversion.upper w hb (by linarith only [hΔ.2] : 0 ≤ 3-Δ) h hA'
  have hB := one_le_mul_of_one_le_of_one_le hA (Inversion.one_le_increase w b (3-Δ))
  obtain ⟨Y,hY⟩ := hg.reads hc ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hy := hY.exp_mem hΔ hr hg (zero_lt_one.trans_le hB)
  obtain ⟨u,hΩ,hM,hj⟩ := hcov.inverse hR
  have heq : u (j₀ (fieldSource hx)) = j₀ (fieldSource hy) := by
    rw [hj]
    exact congrArg j₀ (Inversion.source hd hs hm w hb hΔ h hA' hX hY hx hy)
  have hp' := physical_half r hν hS ha hl hn hu hv ht he hp hQ K hΔ hr hg hB hY hy
  refine Prepares.transport u hΩ hM heq ?_
  exact hp'.mono le_rfl (by unfold diskCost w b; exact le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
end
