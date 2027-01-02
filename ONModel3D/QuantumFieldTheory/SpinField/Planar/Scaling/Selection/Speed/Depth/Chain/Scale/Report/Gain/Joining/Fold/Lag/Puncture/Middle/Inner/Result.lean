module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Inner.Fund

/-! Uniform moments for a reduced terminal ring at every late layer, with the original marker and the original reference distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Inner

open Critical Filter Finset Reference TreeJet WordJet
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Recovery.Letter (Sensor)
open Meet.Mixing (mean)
open Survey (shell thickness extentBox Index)
open Expense (Price Record Deep Census)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {s j m g k n L : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {l : Filter ℕ} {N : ℕ → ℕ}
    {ν : State} {ε η α Z C₀ M H σ W : ℝ} {v : Price ν m ε}
    {q : Letters A} {mark : Fin 2 → A → ℝ} {x : X}
    {hc : Meet.Mixing.Interior K} {a : Signal.Mark}
    {p : List Signal.Mark} {i : Index p}

set_option maxHeartbeats 2100000 in
theorem result (hg : Growth ν α Z) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (hprod : Production l N K U) (hint : Expense.Internal l N β U) (hres : Respects β K)
    (hmark : Expense.Marked β mark) (g : ℕ) (C₀ : ℝ) (k n : ℕ) (hε : 0 < ε) :
    ∃ d, ∀ᶠ s in l, ∀ j ∈ Icc d (N s),
    Baseline U s (-(j:ℤ)) → Consistent U s (-(j:ℤ)) → ∀ q : Letters A,
    (∀ T, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := T) = mean q T) →
    ∀ L ≥ 1, ∀ P : Sensor A 0 L, Carrier.Spin.Covariant β (Carrier.reader P) →
    (Carrier.reader P).draw ν = q →
    ∀ x, ‖x‖ ≤ 1 → ∀ p : List Signal.Mark, ∀ i : Index p, ∀ σ W : ℝ, 0 < σ → 0 ≤ W →
    Record K (max g 16) j [reduced σ W (p.get i)] →
    leg ν ((p.get i).2.1*width L) ≤ C₀ *
      Real.sqrt (Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) mark p q i) *
      leg ν L →
    Cost K (max g 16) j k n U s mark (reduced σ W (p.get i)) x
      (height K g j mark p q i σ W) (exp (ε*j)) := by
  obtain ⟨v⟩ := Expense.price hg hm hε
  obtain ⟨M,hM,hu⟩ := Expense.marker_bound mark
  obtain ⟨d,hd⟩ := Expense.depth v hprod hc hint hres (max g 16) k (2*n)
    (max 1 (2*v.C*C₀)) M
  have hv : ∀ᶠ z in late l N, Deep v hc β U (max g 16) k (2*n) (max 1 (2*v.C*C₀)) M
      z.1 z.2 := later_iff.mpr ⟨d,hd⟩
  refine later_iff.mp ?_
  filter_upwards [hv,Expense.census hprod.sparse k (k*(2*n)) hε]
    with z he ht hb hco q hq L hL P hp hdraw x hx p i σ W hσ hw hr hs
  exact terminal he hr hM hu hmark (le_max_left ..) hb hco hq hL P hp hdraw
    (pay v hσ hw hr hs) hx (ht x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Inner
end
