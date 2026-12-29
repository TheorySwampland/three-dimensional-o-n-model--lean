module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Lift.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Commutant

/-! The physical embedding of the joint reconstruction is determined
by strong convergence of the two-colour truncated words. Every open
region satisfies the compression test on this same embedding. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Margin
open QFTInfra.WightmanAxiom
open Equator.Loop.Time
open Light.Plane (Hilbert localNet time origin)
open Recovery.Plane (Realization space vacuum)
open Recovery.Plane.Embedding (j j_vacuum)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime)
open UniqueCFT.Entropy.Pulse (planeNet)
open Projection.Gevrey (windows)
open Probe (Letter Traces physical_clock)
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}

private theorem local_of_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Projection.Entire.System A (windows (5/4)))
    (ha : A.IsLocal) (hw : A.Represents W) (hW : IsWightmanMultiplet W)
    {G : Ground H} (J : E →ₗᵢ[ℂ] H) (hΩ : J A.vacuum.val = G.vacuum)
    (h : ∀ O, ∀ B ∈ (G.net.alg O).commutant, ∀ u v : List Letter, ∀ b : Letter, b.LocalIn O →
      ⟪B (J (A.vector (u.map Letter.entry))),J (A.vector (b.entry :: v.map Letter.entry))⟫_ℂ =
        ⟪B (J (A.vector (b.entry :: u.map Letter.entry))),J (A.vector (v.map Letter.entry))⟫_ℂ) :
    LocalEmbedding (ground S ha hw hW) G J := by
  refine ⟨hΩ,?_⟩
  intro O ho B hB
  apply Transfer.mem_commutant_of_letters S hw
    (D := wedgeCoordinates ⁻¹' O) (Evt := fun b => b.LocalIn O)
    (Letter.localIn_eventually ho)
  intro u v b hb
  rw [compress_inner,compress_inner]
  exact h O B hB u v b hb

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2} {M : MomentFamily 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {q : ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ}

theorem local_embedding
    (r : Realization ρ ν.toMeasure Q π X (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hM : Reconstructs Q M W)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ y > (0:ℝ), line Q y ≤ line Q 1 * y ^ (-q))
    {G : Ground (Hilbert hν hv (ht.mono_left hu))}
    {T : Translation (Hilbert hν hv (ht.mono_left hu))}
    (hΩ : G.vacuum = origin hν hv (ht.mono_left hu))
    (hT : T.Covariant G.net.alg)
    (htime : ∀ s : ℝ, T.op (ofSpaceTime s 0 0) = time hν hv (ht.mono_left hu) s)
    (hball : ∀ y : ℂ, ∀ r > 0, localNet hν hv (ht.mono_left hu) (Metric.ball y r) ≤
      planeNet G.net (Metric.ball y r))
    (D : Projection.Entire.System A (windows (5/4)))
    (hA : A.IsLocal) (hw : A.Represents W) (P : Traces hM.1) :
    ∃ I : E →ₗᵢ[ℂ] space Q, LocalEmbedding (ground D hA hw hM.2.2.2.1) G
        ((j r hν hS ha hl hn hu hv ht he).comp I) ∧
      ∀ w : List Letter, Tendsto
        (fun n => P.product (physical_clock r hν hS ha hl hn hu hv ht he) n w (vacuum Q))
        atTop (𝓝 (I (A.vector (w.map Letter.entry)))) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨I,hv₀,hI⟩ := P.strong_lift r hν hS ha hl hn hu hv ht he hp hQ hM
    hq h₂ hy hd D.regular D.adjoint hw hM.2.2.2.1
  refine ⟨I,local_of_weak D hA hw hM.2.2.2.1 _ ?_ ?_,hI⟩
  · change j r hν hS ha hl hn hu hv ht he (I A.vacuum.val) = _
    rw [hv₀,j_vacuum,hΩ]
  intro O B hB u v b hb
  exact P.lifted_weak r hν hS ha hl hn hu hv ht he hp hQ
    (zero_lt_one.trans hq) h₂ hy hd (G := G) (T₀ := T) hT htime hball I
    (A := A) hI hB u v b hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
