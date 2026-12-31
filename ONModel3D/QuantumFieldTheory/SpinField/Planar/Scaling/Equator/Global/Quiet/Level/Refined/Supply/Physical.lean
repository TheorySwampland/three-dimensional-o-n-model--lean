module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Supply.Disk

/-! The actual Euclidean shift, field sign motion and modular
rotations act on the same magnetic subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Supply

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

open Planar.Recovery.Plane.Cone.Physical (translation_vacuum)
open Planar.Recovery.Plane (space past halfSpace recordSpace)
open Rigid.Special.Axis
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open Level.Even.Sign (shift shift_vacuum embedded image keeps)

local notation "T₀" => Planar.Recovery.Plane.Cone.Physical.translation hν hv (ht.mono_left hu)

theorem physical (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    {c Δ A : ℝ} {hc : Stress.ConformalLaw Q Δ} {hd : Scales Q Δ}
    {hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q}
    (hcov : Disk.Covers hd hc hm P₀ j₀)
    (hunit : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Set.Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hA : 0 < A) (B : ℝ) :
    Available hunit P₀ j₀ A B := by
  obtain ⟨_,_,hm',-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  have hj : j₀ (Planar.Recovery.Plane.vacuum Q) = (P₀).vacuum :=
    j_vacuum r hν hS ha hl hn hu (nested_le U hv) ht he
  have hact : Fan.Acts ((P₀).net.cut 0) j₀ hm'.1 c := by
    intro ψ Y hY hs
    exact RayReading.action r hν hS ha hl hn hu hv ht he hp hQ K hY hs
  have g := Trace.actual_grid hν hS ha hl hn hu hv ht he
  have hs : Slides hc P₀ j₀ := by
    intro w R
    exact ⟨translation T₀ (plane w),translation_vacuum hν hv (ht.mono_left hu) _,
      Disk.shift_circle g.covariant _ _,Disk.translated r hν hS ha hl hn hu hv ht he hc w⟩
  have hk : Reverses P₀ j₀ (keeps hν hS hl) := by
    refine ⟨Level.Even.Sign.shift hν hv (ht.mono_left hu),shift_vacuum hν hv (ht.mono_left hu),
      embedded r hν hS ha hl hn hu hv ht he,fun E => ?_⟩
    have h : planeNet (P₀).net E = Light.Plane.localNet hν (nested_le U hv)
        (ht.mono_left hu) (interior E) :=
      (planeNet_open (P₀).net (isOpen_interior (s := E))).symm.trans (g.plane isOpen_interior)
    rw [h]
    exact Level.Even.Sign.image hν hv (ht.mono_left hu) _
  exact available hν hS hp hQ hn hunit hΔ hr hj
    (angleReach r hν hS ha hl hn hu hv ht he hp hQ) hact hs hcov hk hA B

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Supply
