module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered.Injective
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bare

/-! A strong limit of the actual magnetic words realizes the full
time-zero magnetic sector. This says nothing about whether the magnetic
sector is the whole physical Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.WightmanAxiom
open Probe (Letter Traces)
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {q : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)}

theorem magnetic_surjective
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (hM : Reconstructs Q M W) (T : Traces hM.1)
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto
      (fun n => T.product (Probe.physical_clock r hν hS ha hl hn hu hv ht he) n w (vacuum Q))
      atTop (𝓝 (I (A.vector (w.map Letter.entry))))) :
    Function.Surjective I := by
  let L := LinearMap.range I.toLinearMap
  have hc : IsClosed (L : Set (space Q)) :=
    I.isometry.antilipschitzWith.isClosed_range I.isometry.uniformContinuous
  have : CompleteSpace L := hc.completeSpace_coe
  have hL : L = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    refine eq_bot_iff.mpr fun u hu' => ?_
    rw [Submodule.mem_bot]
    have ho : ∀ x, ⟪u,I x⟫_ℂ = 0 :=
      fun x => (L.mem_orthogonal' u).mp hu' _ ⟨x,rfl⟩
    have hraw := bare_word r hν hS ha hl hn hu hv ht he hp hQ hq h₂ hy hd
      hM T hr had hw I hI u ho
    have hz := injective_product_inner_zero r hν hS ha hl hn hu hv ht he hp hQ hq h₂ hy hd
      hM T u hraw
    exact trace_total hν hS ha hl hp hQ T (zero_lt_one.trans hq) h₂ hy hd u hz hn
  intro v
  change v ∈ L
  rw [hL]
  exact Submodule.mem_top

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
