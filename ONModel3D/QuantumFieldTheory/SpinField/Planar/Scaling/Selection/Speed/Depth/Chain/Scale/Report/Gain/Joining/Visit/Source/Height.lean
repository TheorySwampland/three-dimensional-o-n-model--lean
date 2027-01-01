module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Arbitrary
import Mathlib.Tactic.Linarith

/-! Read all marked heights of the same source family before passing to a moving spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data Heights)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}

open NonGaussian MeasureTheory
open Equator.Rigid (Measured)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {φ : RealTest}
    {sp : Spectrum Q Δ} {d : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {B : ℕ} {h k L : ℝ}

set_option maxHeartbeats 2000000 in
theorem heights (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto z l (𝓝 0))
    (hs : ∀ᶠ i in l, (fun j => g j (z i)) = 0)
    (ha : ∀ᶠ i in l, Data (P i) (y.kernel (z i)) (y.exponent (z i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : φ ≠ 0)
    (hw : Measured ν S φ) (hQ : Q ∈ clusterLaws ν S φ)
    (hL : 4096 ≤ L) (hh : 0 < h) (hhk : h < k) (hk : k ≤ Mobius.Table.unit/2)
    (hB : 1 < B) (hv : Admits (sp := sp) u d h k L B) :
    Heights l (y.kernel ∘ z) (y.exponent ∘ z) Q Δ := by
  intro D hD
  have hD' : 3 ≤ D + 1 := by linarith only [hD]
  obtain ⟨p,hp,hfin,n,m,e,f,x,hx⟩ :=
    spacious_height sp d hν hS hf hw hQ hL hh hhk hk hB hD'
  obtain ⟨j,⟨w,q,hq⟩,he⟩ := (hx.and (hv _ hD' p hp n m e f x)).exists
  obtain ⟨θ,Y,H,hθ,hH,hY,ht⟩ := he w q hq
  have hB' : 2 < q.frame.ratio.val := by
    linarith only [q.result.valid.fit.protect,q.result.valid.fit.ratio_ge]
  exact ⟨_,hB',_,mul_pos two_pos q.gain.rate_pos,
    q.faster (le_of_lt (lt_add_one D)) rfl,n,
    y.fixed_returns q hi hg hz hs ha hH hY ht hθ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
