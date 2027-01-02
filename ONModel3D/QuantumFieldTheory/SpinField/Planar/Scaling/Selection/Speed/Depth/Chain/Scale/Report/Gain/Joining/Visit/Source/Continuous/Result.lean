module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Continuous.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-! The same neighborhood of the stationary zero set gives continuous kernels of every arity at every configuration of distinct points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open QFTInfra.Foundation (Config)
open Joint.Detect (tiny)
open Filter Module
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
    {n : ℕ} {S : Set (Config 2 n)} {z : Fin r → ℝ}

theorem kernel_continuous (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∀ᶠ ξ in 𝓝 0, (fun i => g i ξ) = 0 →
      ∀ n c, ContinuousOn (y.kernel ξ n c) {x | Function.Injective x} := by
  have hu := (Slot.put_analytic o η (y.x 0)).comp y.analytic
  filter_upwards [Regularity.tested hi hg a.experiment.zero hu,y.ordinary hi hg]
    with ξ ht ho hs n c
  by_cases hn : n = 0
  · subst n
    have he : y.kernel ξ 0 c = fun _ => y.kernel ξ 0 c 0 :=
      funext fun _ => congrArg _ (Subsingleton.elim ..)
    rw [he]
    exact continuousOn_const
  intro x hx
  obtain ⟨S,hS,hm,hi⟩ := exists_compact_subset (Stress.Fixed.Construction.isOpen_injective_config n) hx
  have hc := Regularity.compact y (ht hs) (ho hs) hn c hS (fun _ h => hi h)
  exact (hc.continuousAt (mem_interior_iff_mem_nhds.mp hm)).continuousWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
