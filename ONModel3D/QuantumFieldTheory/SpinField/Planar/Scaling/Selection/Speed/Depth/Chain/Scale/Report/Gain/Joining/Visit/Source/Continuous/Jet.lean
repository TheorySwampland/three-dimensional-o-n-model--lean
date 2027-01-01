module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Dilation

/-! At fixed magnetic spacing, every linear coordinate of the reduced word has a continuous kernel on separated configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity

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

open Selection.Return.Local.Smooth (kernel_smooth)
open Letter.Period.Separated (project)
open Short.Spin (label)

set_option maxHeartbeats 1200000 in
theorem coordinate (u : Short.Free.Fields a α) (M : ℕ)
    (μ : Dual ℝ (Letter.Period.Separated.Quotient a.drift M))
    (c : Fin n → Fin 2) (d : Spacing) (hs : ∀ x ∈ S, Function.Injective x) :
    ContinuousOn (fun x => μ (Mark.moment (u.jet M) (tiny (raw c x) d))) S := by
  let π₀ := project a.drift M
  let H := ∏ _i : Fin n, u.charge M d.val
  let T := μ.comp ((LinearMap.mulLeft ℝ ((π₀ (u.norm M))^n)).comp
    (π₀.toLinearMap.comp (LinearMap.mulLeft ℝ H)))
  let P := label u.spectrum u.seed ∘ c
  have hc : Continuous (fun x : Config 2 n => Short.region x) :=
    continuous_pi fun i => (continuous_apply i.2).comp (continuous_apply i.1)
  have hm : Set.MapsTo Short.region S (Selection.Return.Local.Smooth.separated n) :=
    fun x hx => hs x hx
  refine ((kernel_smooth a M u.prepared.available P T).continuousOn.comp
    hc.continuousOn hm).congr ?_
  intro x hx
  have he : Function.Injective (Short.locations (tiny (raw c x) d)) := hs x hx
  dsimp only [Function.comp_apply]
  rw [Short.Free.Fields.jet,Short.Free.Fields.read,Short.Free.functional_word,
    Short.Free.value,ite_eq_left he,Short.moment]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity
end
