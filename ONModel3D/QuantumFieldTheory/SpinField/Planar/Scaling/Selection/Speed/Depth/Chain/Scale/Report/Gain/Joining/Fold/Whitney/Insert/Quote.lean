module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Unit.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs

/-! Obtain the reference estimate at the exact requested time from the two consecutive physical sensors. The terminal time of the smaller window is included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

open Critical Filter Finset Real Reference TreeJet WordJet NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [Nonempty A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {ν : State} {α H ζ ξ τ : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {l : Filter ℕ} {N T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

theorem issued (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (ha : Growth ν α H) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (h : Exchange.Inputs l N K β q U) (hmark : Expense.Marked β mark)
    (hs : Exchange.Sensors ν ψ e ξ τ hc β q l T)
    (ht : ∀ᶠ s in l, N s ≤ T s) :
    Unit.Quote ν mark q U l N m := by
  obtain ⟨L₀,hL₀,M,hM,hq⟩ := Relay.Positive.invoices hν hf hζ ha hm hc h.production
    h.internal h.respects hmark h.baseline h.consistent h.base h.bounded
  refine ⟨M,hM,?_⟩
  intro k a ha
  have hn : ∀ᶠ z in late l N, z.2 ≤ N z.1 := by
    rw [late,eventually_inf_principal]
    exact .of_forall fun _ h => h
  filter_upwards [late_stage.eventually (hs L₀),late_stage.eventually ht,
    late_high.eventually (eventually_ge_atTop 1),hn,hq k a ha]
    with z hs ht hu hn hq
  have he : z.2 - 1 < T z.1 := by omega
  obtain ⟨L,hL,P,_,_,_,hp⟩ := hs _ he
  rw [Nat.sub_add_cancel (show 1 ≤ z.2 from hu)] at hp
  exact ⟨L,hL₀.trans hL,hq _ hL P hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
