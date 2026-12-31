module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Ray.Action
import Mathlib.Tactic.Linarith

/-! Compact sources yield separating vectors for every bounded
region. A spatial shift puts the source into the interior, so the
boost argument applies there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Critical Filter MeasureTheory NonGaussian Set
open Planar.Recovery.Plane (space Realization future)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open Equator.Loop.Time
open Light.Plane (nested_le)
open UniqueCFT.Modular.Inclusion (Kinematics)
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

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
local notation "htU" => ht.mono_left hu
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

variable {m : MomentFamily 2} {Δ c A T : ℝ} {F : Point 2 → ℝ} {x : Lp ℝ 2 Q.toMeasure}

set_option maxHeartbeats 1400000 in
theorem physical (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : Stress.ConformalLaw Q Δ) (K : Kinematics P₀)
    (hm : RepresentsMoments Q m) (hunit : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hreg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hs : ContDiff ℝ ∞ F) (hf : HasCompactSupport F) (hF : Upper (3-Δ) A F) (hA : 0 ≤ A)
    (hx : DensityReads hunit (future.indicator F) x) (hT : 0 ≤ T)
    (hmem : MemLp (fun w => Real.exp ((T • x : Lp ℝ 2 Q.toMeasure) w)) 2 Q.toMeasure) :
    Fold.Separates P₀ (j₀ (expVector hmem)) := by
  intro R _ hr
  have h := hF.smul hT
  obtain ⟨w,hw,hR⟩ := shift_exists R hr (F := fun z => T*F z) (contDiff_const.mul hs)
    (hf.mul_left (f := fun _ => T)) h.nonneg
  have hy := Refined.Relocate.reads hc w hΔ h (mul_nonneg hT hA)
    (hx.smul ⟨hΔ.1,by linarith only [hΔ.2]⟩ hF hT)
  have hj : j₀ (Planar.Recovery.Plane.vacuum Q) = (P₀).vacuum :=
    j_vacuum r hν hS ha hl hn hu (nested_le U hv) ht he
  have hact : Carries hm c ((P₀).net.cut 0) j₀ :=
    fun {_ _} hψ hq => RayReading.action r hν hS ha hl hn hu hv ht he hp hQ K hψ hq
  have hz := separation hν hS hp hQ hm hunit hΔ hreg hact hj
    (angleReach r hν hS ha hl hn hu hv ht he hp hQ) hw hy (relocate_mem hc w hmem)
  have hd := covering (G := P₀) (Rigid.Special.Axis.Trace.actual_grid hν hS ha hl hn hu hv ht he).covariant hR hz
  rw [Disk.translated r hν hS ha hl hn hu hv ht he hc,exp_relocate] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
