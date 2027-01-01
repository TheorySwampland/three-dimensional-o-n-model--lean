module
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Physical

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Supply.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Scale
import Mathlib.Tactic.Linarith

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Collar.Limit

/-! Fix the embedding and the normalization before producing the disk
charts. Both are needed to apply the same charts to the compact sources. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar

open Cap.Norm (bounds)
open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Equator.Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane (space common)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open Planar.Recovery.Plane.Cone.Physical (translation_vacuum)
open Rigid.Special.Axis
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Even.Sign (shift_vacuum embedded image keeps)
open Selection.Speed (spacing)
open scoped Topology

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Modular.Inclusion (Kinematics)
open Planar.Recovery.Plane (Realization)
open Metric

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Frame {Q : FieldLaw 2} {c Δ : ℝ} (G : Ground H)
    (J : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ) : Prop :=
  ∃ (U : Motion H) (k : Keeps Q Level.Even.Sign.antipode),
    let K := Scalar.generated (Scalar.generators J c)
    ∃ w : Scalar.Placement G J U d k, Cross.Full w.half ∧
    (∀ R : ℝ, 0 < R → ∀ (u : Cyclic (planeNet G.net (ball 0 R)) G.vacuum)
      (v : Cyclic (planeNet G.net (ball 0 R)).commutant G.vacuum), Quest.Complete u v K) ∧
    ∀ s : ℝ, 0 < s →
      Gap.Sector (placed (planeNet G.net) s) G.vacuum U K (2*Δ) ∧
      Reservoir.Charts (placed (planeNet G.net) s) G.vacuum U K (2*Δ)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ : ℝ} {s : ℝ}
    (r : Realization ρ ν.toMeasure Q π X (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hP : Q ∈ clusterLaws ν S p) (hc : Conformal (Magnetic.kernel Q) Δ)

local notation "J₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

include hp hP hc in
theorem frame (K : Kinematics P₀) (hD : DiskLaw P₀) (hY : Rays P₀)
    (d : Scalar.Law Q (Real.sqrt (Rigid.line Q 1))⁻¹ Δ) (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hδ : Δ ∈ Ioc (1/2:ℝ) 1)
    (hC : Corner.Circles P₀) : Frame P₀ J₀ d := by
  let G := P₀
  have hd := d.scales
  have hf := d.conformal
  let J := j r hν hS ha hl hn hu (nested_le U hv) ht he
  let V := Level.Even.Sign.shift hν hv (ht.mono_left hu)
  let T₀ := Planar.Recovery.Plane.Cone.Physical.translation hν hv (ht.mono_left hu)
  have g := Trace.actual_grid hν hS ha hl hn hu hv ht he
  have w : Scalar.Placement G J V d (keeps hν hS hl) := by
    refine ⟨j_vacuum r hν hS ha hl hn hu (nested_le U hv) ht he,
      angleReach r hν hS ha hl hn hu hv ht he hp hP,
      embedded r hν hS ha hl hn hu hv ht he,
      (Disk.physical_reflections r hν hS ha hl hn hu hv ht he hp hd hf K hD hY hC).covers,
      ?_,fun s hs => Disk.physical_dilation r hν hS ha hl hn hu hv ht he hp hd hc K hD hY hs⟩
    intro w R
    exact ⟨translation T₀ (plane w),translation_vacuum hν hv (ht.mono_left hu) _,
      Disk.shift_circle g.covariant _ _,Disk.translated r hν hS ha hl hn hu hv ht he hf w⟩
  have him : ∀ E, conjugate V (planeNet G.net E) = planeNet G.net E := by
    intro E
    have hi : planeNet G.net E = Light.Plane.localNet hν (nested_le U hv) (ht.mono_left hu)
        (interior E) :=
      (planeNet_open G.net (isOpen_interior (s := E))).symm.trans (g.plane isOpen_interior)
    rw [hi]
    exact Level.Even.Sign.image hν hv (ht.mono_left hu) _
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hv ht he K
  have m : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  have hd' : 1 < 2*Δ := by linarith only [hδ.1]
  have hb := bounds hν hS hp hP d (keeps hν hS hl) (by linarith only [hδ.1])
  have hf' := shift_vacuum hν hv (ht.mono_left hu)
  obtain ⟨_,_,hm',-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hP
  have hact : Fan.Acts (G.net.cut 0) J hm'.1 (Real.sqrt (Rigid.line Q 1))⁻¹ := by
    intro ψ Y hY hs
    exact RayReading.action r hν hS ha hl hn hu hv ht he hp hP K hY hs
  have hh := Cross.half hν hS hp hP hn d hΔ w hact
  refine ⟨V,_,w,hh,?_,fun s hs => ?_⟩
  · intro R hR u v z hz
    exact Cross.uniqueness w hh 0 hR u v (Quest.physical r hν hS ha hl hn hu hv ht he hp K hD hY d hR u v) hz
  refine ⟨w.sector hs (m.placed hs) q.unit hf' him hd' (by linarith only [hδ.2]) hb,
    m.placed hs,q.unit,hf',fun _ => him _,hd',fun p R hR => ?_⟩
  exact ⟨Q,_,Δ,keeps hν hS hl,d,_,rfl,w.path hs p hR hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar
