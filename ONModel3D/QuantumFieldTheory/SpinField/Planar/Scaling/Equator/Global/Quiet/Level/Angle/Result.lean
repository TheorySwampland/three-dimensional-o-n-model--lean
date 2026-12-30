module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Kinematics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel

/-! Imaginary modular time on the physical net. Transport the reconstructed
boost through the local embedding, using the same grid on which the ordered
magnetic words give the angular continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Probe
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Recovery.Plane (Realization space vacuum)
open Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology

theorem embedding_boost
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {A : JointField 2 E (Fin 2)} (D : System A (windows (5/4)))
    (hA : A.IsLocal) (hw : A.Represents W) (hM : Reconstructs Q M W)
    {J : E →ₗᵢ[ℂ] H} {G : Ground H}
    (hL : MagneticNet.LocalEmbedding (MagneticNet.ground D hA hw hM.2.2.2.1) G J)
    (t : ℝ) (x : E) :
    J (Transfer.lorentzBoost D.regular D.adjoint hw hM.2.2.2.1 t x) =
      unitary (standard G.base.1 G.base.2) t (J x) := by
  obtain ⟨K⟩ := MagneticNet.kinematics D hA hw hM
  obtain ⟨C,hC⟩ := Margin.Wedge.conjugation hM D.regular D.adjoint hw
  have hb := (MagneticNet.wedge_identity D hA hw hM.2.2.2.1 C hC).1 (Real.exp t)
  have hu := boostAt_eq G.base (Real.exp t)
  rw [Real.log_exp] at hb hu
  exact (congrArg (fun B : E ≃ₗᵢ[ℂ] E => J (B x)) hb.symm).trans
    (((hL.boost_mirror K).1 (Real.exp t) x).trans
      (congrArg (fun B : H ≃ₗᵢ[ℂ] H => B (J x)) hu))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "P₀" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

theorem angleReach_of_lift (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {A : JointField 2 E (Fin 2)}
    (hM : Reconstructs Q M W) (D : System A (windows (5/4))) (hA : A.IsLocal) (hw : A.Represents W)
    {P : Ground H} (L : space Q →ₗᵢ[ℂ] H) (I : E →ₗᵢ[ℂ] space Q)
    (hL : MagneticNet.LocalEmbedding (MagneticNet.ground D hA hw hM.2.2.2.1) P (L.comp I))
    (T : Traces hM.1) (hT : ∀ w : List Letter, Tendsto
      (fun n => T.product (physical_clock r hν hS ha hl hn hu (nested_le U hv) ht he) n w (vacuum Q))
      atTop (𝓝 (I (A.vector (w.map Letter.entry))))) :
    AngleReach L (standard P.base.1 P.base.2) (tilt_preserving hν hS hp hQ) := by
  have hs := MagneticNet.magnetic_surjective r hν hS ha hl hn hu (nested_le U hv) ht he
    hp hQ hM T D.regular D.adjoint hw I hT
  let e := LinearIsometryEquiv.ofSurjective I hs
  have hJ (x : space Q) : L.comp I (e.symm x) = L x := congrArg L (e.apply_symm_apply x)
  intro θ hθ Y hY
  have h := lorentz_reach hν hS ha hl hn r hu (nested_le U hv) ht he hp hQ hM
    D.regular D.adjoint hw T e hT (tilt_preserving hν hS hp hQ) hθ Y hY
  rw [← hJ,← hJ]
  exact Reach.map
    (U := fun t => (Transfer.lorentzBoost D.regular D.adjoint hw hM.2.2.2.1 t).toLinearIsometry)
    (V := fun t => (unitary (standard P.base.1 P.base.2) t).toLinearIsometry)
    (L.comp I) (embedding_boost D hA hw hM hL) h

/-- Every square-integrable sector reading continues up to the angle
where its rotated support is still above the time plane. -/
theorem angleReach (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    AngleReach j₀ (standard (P₀).base.1 (P₀).base.2) (tilt_preserving hν hS hp hQ) := by
  obtain ⟨M,W,hM,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  obtain ⟨E,hE,hI,hC,A,hr,had,hA,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  let g := Trace.actual_grid hν hS ha hl hn hu hv ht he
  obtain ⟨D,I,-,hL,-,-,T,hT⟩ := MagneticNet.on_grid r hν hS ha hl hu hv ht he
    g.generation.generated g.cyclic hp hM hr had hA hw
  exact angleReach_of_lift r hν hS ha hl hn hu hv ht he hp hQ hM D hA hw (P := P₀) j₀ I hL T hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
