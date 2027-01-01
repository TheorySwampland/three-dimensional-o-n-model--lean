module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Dominate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Recover

/-! Uniform integrability of all compact densities identifies the real source moments at the same stationary point. -/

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

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment (generate represents)

theorem test_domination (hd : Admissible F η d)
    {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    ∃ H : Config 2 n → ℝ, Integrable H ∧ ∀ ξ, y.PricedAt d ξ →
      AEStronglyMeasurable (fun x => y.kernel ξ n c x * ∏ i, f i (x i)) ∧
      ∀ᵐ x : Config 2 n, ‖y.kernel ξ n c x * ∏ i, f i (x i)‖ ≤ H x := by
  refine y.dominate c hd
    (continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)) ?_
  have hu := isCompact_pi_infinite (s := fun i => tsupport ⇑(f i)) hf
  refine hu.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hu.isClosed)
  intro x hx i
  exact subset_tsupport _ (prod_ne_zero_iff.mp (Function.mem_support.mp hx) i (mem_univ _))

theorem compact_moments (hd : Admissible F η d) {ξ : Fin r → ℝ} (h : y.PricedAt d ξ)
    {μ : FieldLaw 2} (hm : Reference.Generates (Reference.line (generate (y.kernel ξ))) μ) :
    RepresentsCompactMoments μ (y.kernel ξ) := by
  refine represents hm (y.exchangeable ξ) ?_
  intro k a f hf
  obtain ⟨H,hH,h₁⟩ := y.test_domination a hd hf
  exact hH.mono' (h₁ ξ h).1 (h₁ ξ h).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
