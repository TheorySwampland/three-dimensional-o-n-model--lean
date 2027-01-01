module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Admits
import Mathlib.Tactic.Linarith

/-! Choose the height before the period power and retain fixed labels on the neighborhood provided by its analytic extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Period.Separated (residue residue_project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "β" => (width m:ℝ)

open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Eliminate (low Label)

namespace Survey

variable (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}
    {T ι : Type} [Fintype T] [Fintype ι] [MeasurableSpace T] [DiscreteMeasurableSpace T]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {q L h k v₀ : ℝ} [FiniteDimensional ℝ (low Q Δ q)] {j B : ℕ}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis T ℝ (low Q Δ q)}
    {f : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal q)}
    {d : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : T → Label h k →₀ ℝ} {d₀ : T → Mobius.Table.Outside →₀ ℝ}
    (t : Template sp e f d h k L B j c₀ d₀ v₀)

open NonGaussian MeasureTheory
open Equator.Rigid (Measured)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Arbitrary arbitrary)
open Mobius.Table (Outside)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {φ : RealTest}

set_option maxHeartbeats 2000000 in
theorem arbitrary_returns
    (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto z l (𝓝 0))
    (hs : ∀ᶠ i in l, (fun j => g j (z i)) = 0)
    (ha : ∀ᶠ i in l, Data (P i) (y.kernel (z i)) (y.exponent (z i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : φ ≠ 0)
    (hw : Measured ν S φ) (hQ : Q ∈ clusterLaws ν S φ)
    (hL : 4096 ≤ L) (hh : 0 < h) (hhk : h < k) (hk : k ≤ Mobius.Table.unit/2)
    (hB : 1 < B) (hv : Admits (sp := sp) u d h k L B) :
    Arbitrary l (y.kernel ∘ z) (y.exponent ∘ z) Q Δ := by
  refine arbitrary sp ha (y.exponent_limit hz) (y.kernel_limit hz) ?_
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

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
