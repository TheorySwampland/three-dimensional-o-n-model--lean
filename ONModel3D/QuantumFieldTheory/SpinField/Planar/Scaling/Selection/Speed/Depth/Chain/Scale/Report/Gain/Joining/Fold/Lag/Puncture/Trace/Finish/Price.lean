module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs

/-! Obtain the actual reciprocal price on every leg of every permitted word. Restrict the same late filter to a shorter final interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Finish

open Critical Filter Reference TreeJet WordJet NonGaussian
open Real (exp)
open Relay.Layout (Placed domain)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Survey (Index)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m g : ℕ} {α H ζ ξ τ : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {l : Filter ℕ} {T T' : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

set_option maxHeartbeats 3400000
set_option maxRecDepth 6000

theorem shorter (hh : ∀ᶠ s in l, T' s ≤ T s) : late l T' ≤ late l T := by
  have ht : ∀ᶠ a in late l T', a.2 ≤ T' a.1 := by
    rw [late,eventually_inf_principal]
    exact .of_forall fun _ h => h
  exact le_inf inf_le_left (le_principal_iff.mpr
    ((ht.and (late_stage.eventually hh)).mono fun _ h => h.1.trans h.2))

theorem prices (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hg : Growth ν α H) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (h : Exchange.Inputs l T K β q U) (hmark : Expense.Marked β mark)
    (hh : ∀ᶠ s in l, T' s ≤ T s) :
    ∃ L₀ ≥ 1, ∃ M ≥ (1:ℝ), ∀ k : ℕ, ∀ θ > (0:ℝ), ∀ᶠ a in late l T',
      ∀ L ≥ L₀, ∀ P : Sensor (A × Tag.Bits) 0 L,
      Exchange.Reads ν ψ e ξ τ β P (q a.1 (-(a.2:ℤ))) →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ {g : ℕ} {p : List Signal.Mark},
      Expense.Record K g a.2 p → ∀ i : Index p,
        Relay.Positive.Estimate ν mark (q a.1 (-(a.2:ℤ))) U a.1 (-(a.2:ℤ))
          x k a.2 L (p.get i).2.1 θ M := by
  obtain ⟨L₀,hL₀,d₀,_,M,hM,hp⟩ := Relay.Positive.prices hν hf hζ hg hm hc
    h.production h.internal h.respects hmark h.baseline h.consistent h.base
  refine ⟨L₀,hL₀,M,hM,fun k θ hθ => ?_⟩
  filter_upwards [(hp k θ hθ).filter_mono (shorter hh),
    late_high.eventually (Density.Outward.enough hm 1),
    late_high.eventually_ge_atTop d₀] with a hp h₁ h₂ L hL P hP x hx g p hr i
  have hd := (Density.Outward.either hr h₁ le_rfl i).1
  exact hp L hL P hP x hx _ (h₂.trans hd.depth) hd.initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Finish
end
