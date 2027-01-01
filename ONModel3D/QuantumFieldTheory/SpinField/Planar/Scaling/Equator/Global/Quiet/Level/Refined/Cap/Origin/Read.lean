module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Origin.Magnetic
import Mathlib.Tactic.Linarith

/-! Exact magnetic pairing for a positive density with a spatial margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Origin

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (future space)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (reflect point point_apply reflect_apply)
open Cap.Scalar (Test generated generators)
open UniqueCFT.Modular (Cyclic standard)
open scoped Topology Matrix ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ A ε : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {d : Scalar.Law Q c Δ} {F : Point 2 → ℝ}
    {X : Lp ℝ 2 Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

open NonGaussian (betaChi)
open Planar.Recovery.Plane (vacuum)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    [CompleteSpace H] {B : VonNeumannAlgebra H} {Ω x y : H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

theorem scaled (hp : Quarter.Pairs u v x y 1) (r : ℝ) :
    Quarter.Pairs u v ((r:ℂ) • x) ((r:ℂ)^2 • y) 1 := by
  intro Z hZ
  rw [Complex.ofReal_one,one_mul,Read.Mix.expect_smul,inner_smul_right,← hp Z hZ,
    Complex.ofReal_one,one_mul]

theorem match_source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (d : Scalar.Law Q c Δ) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hj : j (Planar.Recovery.Plane.vacuum Q) = Ω) (he : AngleReach j (standard u v) d.tilts)
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} (ha : Fan.Acts B j hm c)
    (h : Upper (3-Δ) A F) (hA : 0 < A) (ho : Behind F)
    (hv : DensityReads d.unit (future.indicator F) X)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure) :
    ∃ a ∈ generated (generators j c), Quarter.Pairs u v (j (fieldSource hx)) a 1 := by
  obtain ⟨hy,hk⟩ := magnetic j d hr ⟨hΔ.1,by linarith only [hΔ.2]⟩ h ho hv
  have h₁ := Quarter.window hν hS hp hQ hn hΔ d.regular ha h hA ho.outside hv
  have h₂ := h₁.reads (hr := hr) (mul_pos hA (prepareScale_pos Δ)) hj he hx hy
  rw [fieldSource,map_smul]
  exact ⟨_,Submodule.smul_mem _ _ hk,scaled h₂ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Origin
end
