module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Cut

/-! Run the adaptive exploration on a finite band. Only the
conditional laws along individual revelations enter the local rule.
A long crossing is the only allowed failure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March

open Finset Function
open Shield.Tree (Balls Reach Through shrink)
open Sweep (State Status exposed start)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {s : State T} {i j : T}

open MeasureTheory
open Frontier (Layout Compare)
open Sweep (Runs Move Live Seen)

variable {Ω A : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} {J : T → Ω → ℝ}
    {a : Ω → A} {θ R r l : ℝ} {Z : Zone B} {L : Layout T} {h m : ℕ}
    {fail : State T → Prop}

structure History (Z : Zone B) (L : Layout T) (R l : ℝ) (J : T → Ω → ℝ) (a : Ω → A)
    (θ : ℝ) (μ ν : Measure Ω) where
  live : Live T Ω
  initial : live (start T) μ ν
  seen : ∀ {s u v}, live s u v → Seen s J u v
  more : ∀ {s u v}, IsProbabilityMeasure u → IsProbabilityMeasure v →
    live s u v → Legal Z R s → Separate L s →
    ∀ i, Next Z s i → l < dist Z.z (B.center i) → Inspect live s i u v J θ
  done : ∀ {s u v}, IsProbabilityMeasure u → IsProbabilityMeasure v →
    live s u v → Legal Z R s → Separate L s → Closed Z s →
    (∀ x, dist Z.z x ≤ l → Inside Z s x) → Compare u v a 0

variable [Fintype T]

theorem History.runs (H : History Z L R l J a θ μ ν)
    (hc : Corridor Z m R r l h) (hr : 0 < r) (hp : Spacing Z L)
    (hf : ∀ s, Legal Z R s → Separate L s → Through B s m Z.z R r h → fail s) :
    Runs fail J a θ μ ν := by
  let run : Live T Ω := fun s u v => H.live s u v ∧ Legal Z R s ∧ Separate L s
  refine ⟨run,⟨H.initial,Legal.start _ _,Separate.start _⟩,?_⟩
  intro s u v hu hv hs
  obtain ⟨hw,ho,he⟩ := hs
  by_cases ht : Through B s m Z.z R r h
  · exact .stopped (hf _ ho he ht) (H.seen hw)
  rcases next_or_closed Z s with ⟨i,hi⟩|hd
  · have hl := lt_of_not_ge fun hx => ht (ho.through hc hi.toActive hx)
    refine (H.more hu hv hw ho he i hi hl).move hi.fresh ?_
    exact fun _ hn _ _ hx => ⟨hx,ho.step hc hi hn,he.step hi ho.toOrdered hp _⟩
  exact .ended (H.done hu hv hw ho he hd fun _ hx => ho.inside hc hr ht hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March
end
