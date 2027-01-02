module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Charge

/-! Use the same two actual laws and the same truncated insertion for both directed references, uniformly over all admissible marks and offsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Critical Filter Finset PowerSeries WordJet TreeJet Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Letter (Word)
open Relay.Layout (size)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m k : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {T : ℕ → ℕ} {τ : ℝ}
    {q : ℕ × ℕ → Letters A} {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}

set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

theorem both (hs : Base.Sample l T K mark U q V k) (hc : ∀ s n, Consistent U s n)
    (hi : Expense.Internal l T β U) (ht : Exchange.Shifted l T U)
    (hm : Expense.Marked β mark)
    (hv : ∀ d ≥ 2, ∀ ε > (0:ℝ), ∀ᶠ z : ℕ × ℕ in late l T,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
        Potential.Posterior.Envelope (q z) k (2*d) (exp (ε*z.2)) (V z.1 z.2 x y))
    (hf : ∀ᶠ z : ℕ × ℕ in late l T, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
      Fixed β k (V z.1 z.2 x y)) (c : ℕ) (M : ℝ) (hτ : 0 < τ) :
    ∃ d₀ : ℕ, ∀ᶠ z : ℕ × ℕ in late l T, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
      Positions (A := A) (X := X) (U := U) (m := m) (s := z.1) (j := z.2) K (hs.baseline z.1 (-(z.2:ℤ)))
        mark (V z.1 z.2) x y d₀ (size m (c*z.2)) k τ (exp (-M*z.2)) := by
  obtain ⟨d₀,H,hp⟩ := price hs (budget m c) (le_max_left ..)
  refine ⟨d₀,?_⟩
  filter_upwards [hp,visit hs hc hi ht hv hf c M H hτ,late_high.eventually (fees M),
    late_high.eventually (fees (M+1))] with z hp hv' he he' x hx y hy Y p i hd v h r
  obtain ⟨h₀,h₁⟩ := hp x hx _ (radius m c z.2) _ hd r.size
  obtain ⟨hQ,hV,hT,hcut⟩ := hv' x hx y hy
  have hu := pairing (hs.baseline _ _) (hc _ _) (V z.1 z.2) x y i h r hT he' h₀ (h₁ 0)
    hm hQ hV
  exact trim hu (Real.exp_pos _).le he h₁ (hcut _ r.target.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
