module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Tilt

/-! Evaluate the analytic local column on the new room using the original lift and period powers. The mark compensation is applied only after summing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration
open Network.Flow.Slot (Room arm armLabel point)
open scoped Ring

variable [Fintype κ] {G : Network.Flow.Frame κ} {γ τ : ℝ}
    {η : Wide} (h : Room F q η (F.ratio.val^3)) (h' : Room G v η (F.ratio.val^3))
    (p : Flow.Slot.Placement F q) (p' : Flow.Slot.Placement G v)
    (hτ : 1 ≤ τ)


open Network.Flow.Joint.Change (localColumn lift lift_analytic)
open Speed.Depth.Radial.Magnetic.Word (period_power period_power_analytic)
open Network.Flow.Slot (analytic_comp)

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {T : Family → ℝ}
    (s₀ : F.Solvable ι N r o T) (D : (ι → ℝ) →L[ℝ] κ → ℝ)

local notation "W" => Mass G v

def replica (x : Table.Map F.Tone) : (Fin r → ℝ) →L[ℝ] Mass G v :=
  (High.tilt hτ).comp (ladder h' p' (lift s₀ η D x)
    (period_power F.long ((s₀.equationAt η).period x)))

theorem replica_analytic (d : s₀.PeriodData) :
    AnalyticAt ℝ (replica h' p' hτ s₀ D) (F.slice o η.width) := by
  have h₁ := analytic_comp (analyticAt_const (v := p'.column η)) (lift_analytic s₀ η D)
  have h₂ := (period_power_analytic F.long).comp_of_eq
    (s₀.equationAt η).period_analytic (d.period_zero η)
  have h₃ := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := (Fin r → ℝ) →L[ℝ] W)
    (F := Flow.Seq ((Fin r → ℝ) →L[ℝ] Fin r → ℝ) →L[ℝ] Flow.Seq ((Fin r → ℝ) →L[ℝ] W))
    Flow.spread _).comp h₁
  have ht := (ContinuousLinearMap.analyticAt (𝕜 := ℝ)
    (E := Flow.Seq ((Fin r → ℝ) →L[ℝ] W)) (F := (Fin r → ℝ) →L[ℝ] W)
    h'.armSum _).comp (Flow.analytic_apply h₃ h₂)
  exact analytic_comp (analyticAt_const (v := High.tilt hτ)) ht

theorem replica_read (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.ends = F.ends) {o' : G.Tables}
    {x : Table.Map F.Tone} {x' : Table.Map G.Tone} (hx : Matches τ η o o' x x')
    {O : Family} (ho : Plain O) (y : Fin r → ℝ) :
    Flow.Slot.pairing h'.fit.one h'.upper η O o' x' (replica h' p' hτ s₀ D x y) =
      Flow.Slot.pairing h.fit.one h.upper η O o x (localColumn s₀ h p D x y) :=
  matches_ladder h h' p p' hτ _ _ y hp hl he hx ho


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
