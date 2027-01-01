module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Convergence

/-! Convergence of every compact diagonal follows by domination on the rescaled cube. -/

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
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data Heights KernelBound)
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

open QFTInfra.Foundation (Point Config)
open MeasureTheory Finset
open Slot (shrinkBy)
open Letter.Period.Magnetic.Initial (Layout Good Admissible good)
open Letter.Period.Magnetic.Packing (Points)

variable {n : ℕ} {q R d : ℝ} {b : Spacing} {p : ℤ}
    (L : Initial.Layout F R q) (c : Fin n → Fin 2)

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment (diagonal density)
open Equator.Rigid (normalizedKernel)
open Critical (projectTest hasCompactSupport_projectTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable [l.IsCountablyGenerated]

theorem compact_integral (hd : Admissible F η d) (hz : Tendsto z l (𝓝 0))
    (hp : ∀ᶠ i in l, y.PricedAt d (z i))
    {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    Tendsto (fun i => ∫ x : Config 2 n, y.kernel (z i) n c x * ∏ j, f j (x j)) l
      (𝓝 (∫ x : Config 2 n, normalizedKernel Q n c x * ∏ j, f j (x j))) := by
  obtain ⟨H,hH,h⟩ := y.test_domination c hd hf
  refine tendsto_integral_filter_of_dominated_convergence H
    (hp.mono fun i hi => (h (z i) hi).1) (hp.mono fun i hi => (h (z i) hi).2) hH ?_
  filter_upwards [ae_injective_config n] with x hx
  exact (y.kernel_limit hz n c x hx).mul_const _

theorem compact_diagonal (hd : Admissible F η d) (hz : Tendsto z l (𝓝 0))
    (hp : ∀ᶠ i in l, y.PricedAt d (z i))
    (f : SpinTest 2) (hf : HasCompactSupport ⇑f) (n : ℕ) :
    Tendsto (fun i => diagonal (y.kernel (z i)) f n) l
      (𝓝 (diagonal (normalizedKernel Q) f n)) := by
  refine tendsto_finsetSum Finset.univ fun a _ => ?_
  exact y.compact_integral a hd hz hp
    (f := fun j => projectTest (N := 2) (a j) f)
    (fun j => hasCompactSupport_projectTest hf _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
