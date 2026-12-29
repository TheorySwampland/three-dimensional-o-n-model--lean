module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Growth.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical
import Mathlib.Tactic.Linarith

/-! At an upper supporting power, an actual ordered joint reconstruction
embeds locally into the physical grid. The embedding and the two-colour
wedge dynamics use the same field and the same realization of its law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Set
open QFTInfra.WightmanAxiom
open Equator.Loop.Time
open Light.Plane (nested_le localNet origin)
open Recovery.Plane (Realization space)
open Recovery.Plane.Embedding (j)
open Recovery.Plane.Cone.Physical (translation translation_vacuum translation_time)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Geometry.Pulse (plane_develop isOpen_develop)
open UniqueCFT.Entropy.Pulse (planeNet_open)
open Projection.Gevrey (windows)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2} {M : MomentFamily 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {q : ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}

theorem on_grid
    (r : Realization ρ ν.toMeasure Q π X (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hg : Generated (localNet hν (nested_le U hv) (ht.mono_left hu)))
    (hc : ∀ D : Set ℂ, IsOpen D → D.Nonempty →
      Cyclic (localNet hν (nested_le U hv) (ht.mono_left hu) D)
        (origin hν (nested_le U hv) (ht.mono_left hu)))
    (hp : p ≠ 0) (hM : Reconstructs Q M W)
    (hq : 1 < q) (hhi : q < 3/2) (hy : 0 < line Q 1)
    (hd : ∀ y > (0:ℝ), line Q y ≤ line Q 1 * y ^ (-q))
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hA : A.IsLocal) (hw : A.Represents W) :
    ∃ (D : Projection.Entire.System A (windows (5/4))) (I : E →ₗᵢ[ℂ] space Q),
      let hn := (cluster_competes hν hS hp (show Q ∈ clusterLaws ν S p from ⟨a,ha,hl⟩)).1
      let J := (j r hν hS ha hl hn hu (nested_le U hv) ht he).comp I
      let Tm := Transfer.translation hr had hw hM.2.2.2.1
      let T := translation hν hv (ht.mono_left hu)
      Nonempty (Kinematics (ground D hA hw hM.2.2.2.1)) ∧
      LocalEmbedding (ground D hA hw hM.2.2.2.1)
        (Lower.Surface.openGround (Lower.Surface.ground (Lower.Surface.speed hν hv (ht.mono_left hu))
          hg (translation_vacuum hν hv (ht.mono_left hu)) hc)) J ∧
      (∀ s x, J (Tm.op (ofSpaceTime s 0 0) x) = T.op (ofSpaceTime s 0 0) (J x)) ∧
      (∀ s x, J (Tm.op (s,0,s) x) = T.op (s,0,s) (J x)) ∧
      ∃ P : Probe.Traces hM.1, ∀ w : List Probe.Letter, Tendsto
        (fun n => P.product (Probe.physical_clock r hν hS ha hl hn hu (nested_le U hv) ht he)
          n w (Recovery.Plane.vacuum Q)) atTop (𝓝 (I (A.vector (w.map Probe.Letter.entry)))) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hn := (cluster_competes hν hS hp hQ).1
  have h₂ : q < 2 := by linarith only [hhi]
  obtain ⟨P⟩ := Probe.traces hν hS hp hQ hM.1 (zero_lt_one.trans hq) h₂ hy hd
  have D := system hr had hw hM.2.2.2.1 (Transfer.growth_of_support hν hS hp hQ hM hq hhi hy hd)
  let G := Lower.Surface.openGround (Lower.Surface.ground (Lower.Surface.speed hν hv (ht.mono_left hu))
    hg (translation_vacuum hν hv (ht.mono_left hu)) hc)
  have hT := (Recovery.Plane.Cone.Physical.spatial hν hv (ht.mono_left hu)).covariant hg
  obtain ⟨I,hI,hlim⟩ := local_embedding r hν hS ha hl hn hu (nested_le U hv) ht he hp hM hq h₂ hy hd
    (G := G) rfl hT (translation_time hν hv (ht.mono_left hu)) (by
      intro y d _
      rw [planeNet_open _ Metric.isOpen_ball]
      exact Lower.Surface.open_compatible (translation hν hv (ht.mono_left hu)) hg
        Metric.isOpen_ball (isOpen_develop Metric.isOpen_ball)
        (image_subset_iff.mpr (plane_develop _).ge)) D hA hw P
  let J := (j r hν hS ha hl hn hu (nested_le U hv) ht he).comp I
  let Tm := Transfer.translation hr had hw hM.2.2.2.1
  let T := translation hν hv (ht.mono_left hu)
  have heq (s : ℝ) (x : E) :
      J (Tm.op (ofSpaceTime s 0 0) x) = T.op (ofSpaceTime s 0 0) (J x) := by
    have hclock := Probe.physical_clock r hν hS ha hl hn hu (nested_le U hv) ht he
    have ht' : T.op (ofSpaceTime s 0 0) = Light.Plane.time hν (nested_le U hv)
        (ht.mono_left hu) s := translation_time hν hv (ht.mono_left hu) s
    rw [ht']
    change j r hν hS ha hl hn hu (nested_le U hv) ht he
      (I ((Transfer.translation hr had hw hM.2.2.2.1).op (ofSpaceTime s 0 0) x)) = _
    rw [time_intertwines P hclock I hlim hr had hw hM.2.2.2.1]
    exact Margin.clock_intertwines r hν hS ha hl hn hu (nested_le U hv) ht he (by simp) _
  have hnormal := normal_translation D hA hw hM hI hT
    (translation_vacuum hν hv (ht.mono_left hu)) (Null.spectrum hν hv (ht.mono_left hu)) heq
  exact ⟨D,I,kinematics D hA hw hM,hI,heq,hnormal,P,hlim⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
