module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Canvas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Release

/-! Transfer posterior prices on an actual experiment to every
translated angular pin set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)

variable {A U : Type} [Nonempty A] [Nonempty U] {m R L : ℕ} {v : Site}
    {Γ : Finset Site} {D : Layout m}


open UniqueCFT.Report (Law)
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ν : ProbabilityMeasure Ω} {ρ : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {q : Reference.Letters A} {κ δ : ℝ} {P : Sensor A 0 L}
    (hν : IsFreeBoundaryState betaChi ν) (r : Rows D A)
    (t : Balance.Track A ρ J b G) (p : Prices D A)
    (hp : Reported ν q P κ δ) (h : Extract.Plane r P v R)
    (hf : Fits (canvas L (combine R m)) D.region (translation m L v))

local notation "vol" => (r.volume t p hν)
local notation "π" => (chart (A := A) (U := U) h.room hf)
local notation "a₀" => (Extract.field hν r t p hp h)

set_option maxHeartbeats 800000 in
theorem pins [MeasurableSpace.CountableOrCountablyGenerated
      (Tape A (combine R m) (canvas L (combine R m))) (Tape A (combine R m) (canvas L (combine R m)))]
    (g : (vol).Readings) {n t₀ : ℕ} {ε : ℝ} (hn : n ≤ combine R m)
    (hc : ∀ i ∈ box n, ∀ T ⊆ box (combine R m), i ∈ T →
      Posterior.Priced (vol).weight (broad D v R L T) (brief D v R L t₀ i (T ∩ Trace.window t₀ i))
        (Posterior.target L i ∘ (π).view) ε) :
    Shielded P (a₀ g).joint.toMeasure t₀ n ε := by
  have hms : MeasurableSingletonClass (D.State A U) :=
    inferInstanceAs (MeasurableSingletonClass ((i : D.Index) → D.letter A U i))
  have : IsProbabilityMeasure (Weight.law (Λ := D.region) (W := D.State A U)
      (vol).weight) := (vol).weight_prob
  let release := @Project.release A (D.State A U) inferInstance inferInstance inferInstance inferInstance inferInstance hms
  refine release (Λ := D.region) (w := (vol).weight) (p := (π)) (long := broad D v R L) (nearby := brief D v R L t₀)
    (fun _ hT => covers hT) ?_ (a₀ g).stationary (maps hν r t p hp h hf g)
    (fun _ _ => hf.matching (W := D.State A U) (onto h.room) _) (fun _ _ _ _ _ => hf.matching (W := D.State A U) (onto h.room) _) hc
  intro i hi
  exact includes (Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hi).trans (Nat.cast_le.mpr hn)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
