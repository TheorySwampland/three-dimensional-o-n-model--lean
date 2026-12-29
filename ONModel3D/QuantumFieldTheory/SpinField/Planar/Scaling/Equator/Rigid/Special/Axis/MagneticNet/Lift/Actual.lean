module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Ground
import Mathlib.Tactic.Linarith

/-! The reconstruction and the physical grid on a single realizing
sequence. The image is precisely the range of the magnetic embedding. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Set
open QFTInfra.WightmanAxiom
open Equator.Loop.Time
open Light.Plane (nested_le Hilbert)
open Recovery.Plane (Realization space)
open Recovery.Plane.Embedding (j)
open Recovery.Plane.Cone.Physical (translation)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open Projection.Gevrey (windows)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2} {M : MomentFamily 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {q : ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}

theorem Trace.actual_grid {z : Spacing → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) :
    Trace.Grid hν hv (ht.mono_left hu) where
  generation := Recovery.Plane.Physical.generation hν hS ha hl hn hu hv ht he
  exterior := Lower.Duality.exterior_actual hν hv (ht.mono_left hu)
  cyclic := Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hv ht he
  speed := Lower.Surface.speed hν hv (ht.mono_left hu)

namespace MagneticNet

theorem on_physical
    (r : Realization ρ ν.toMeasure Q π X (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hM : Reconstructs Q M W)
    (hq : 1 < q) (hhi : q < 3/2) (hy : 0 < line Q 1)
    (hd : ∀ y > (0:ℝ), line Q y ≤ line Q 1 * y ^ (-q))
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hA : A.IsLocal) (hw : A.Represents W) :
    ∃ (D : Projection.Entire.System A (windows (5/4)))
      (J : E →ₗᵢ[ℂ] Hilbert hν (nested_le U hv) (ht.mono_left hu)),
      let hn := (cluster_competes hν hS hp (show Q ∈ clusterLaws ν S p from ⟨a,ha,hl⟩)).1
      let Tm := Transfer.translation hr had hw hM.2.2.2.1
      let T := translation hν hv (ht.mono_left hu)
      Set.range J = Set.range (j r hν hS ha hl hn hu (nested_le U hv) ht he) ∧
      Nonempty (Kinematics (ground D hA hw hM.2.2.2.1)) ∧
      LocalEmbedding (ground D hA hw hM.2.2.2.1)
        (Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he) J ∧
      (∀ s x, J (Tm.op (ofSpaceTime s 0 0) x) = T.op (ofSpaceTime s 0 0) (J x)) ∧
      ∀ s x, J (Tm.op (s,0,s) x) = T.op (s,0,s) (J x) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hn := (cluster_competes hν hS hp hQ).1
  have g := Trace.actual_grid hν hS ha hl hn hu hv ht he
  obtain ⟨D,I,hK,hL,hT,hN,P,hP⟩ := on_grid r hν hS ha hl hu hv ht he
    g.generation.generated g.cyclic hp hM hq hhi hy hd hr had hA hw
  have h₂ : q < 2 := by linarith only [hhi]
  have hs := magnetic_surjective r hν hS ha hl hn hu (nested_le U hv) ht he
    hp hQ hq h₂ hy hd hM P hr had hw I hP
  refine ⟨D,(j r hν hS ha hl hn hu (nested_le U hv) ht he).comp I,?_,hK,hL,hT,hN⟩
  exact hs.range_comp (j r hν hS ha hl hn hu (nested_le U hv) ht he)

end MagneticNet
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
