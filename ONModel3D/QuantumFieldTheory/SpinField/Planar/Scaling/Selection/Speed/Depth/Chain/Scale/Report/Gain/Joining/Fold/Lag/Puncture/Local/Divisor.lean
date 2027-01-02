module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the strong norm of an original mark at every fixed order. Only the absolute depth floor depends on the order, while the reference price is the measured one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries Network
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X}
    {p : List Signal.Mark} {q : ℕ → ℤ → Letters A} {x : X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {κ : Type} {F : Flow.Frame κ} {b : Book κ}
    {ν : State} {β : Group3 →* Equiv.Perm A} {α C C₀ C₁ H M B γ ξ : ℝ}
local notation "Y₀" => shell m g (thickness 4 j)
local notation "T₀" => Survey.panel K Y₀ mark p
local notation "G₀" => Profile.test U s (-(j:ℤ))

def Units (U : ℤ → Reference.Expansion ℕ A X) (mark : Fin 2 → A → ℝ)
    (s j k : ℕ) (x : X) (p : List Signal.Mark) (H : ℝ) :=
  ∀ i : Index p, ∀ z, testNorm k 1 (original mark U s j x (p.get i) z) ≤ exp (H*j)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem original_bound (hc : Consistent U s (-(j:ℤ)))
    (hm : ∀ i z, |mark i z| ≤ exp (1*(j:ℝ)))
    (hn : Whitney.Mark.Normal K g j mark p U s x k (Arm.test 1 k j) γ) :
    Units U mark s j k x p (2+γ) := by
  intro i z
  have hu := (hn i).2.2
  rw [Relay.Positive.divisor_eq hc] at hu
  refine (Expense.restore one_pos k j _).trans ?_
  refine (mul_le_mul_of_nonneg_left (Exchange.Lift.price hm hu (exp_pos _).le _ z)
    (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

variable [Nonempty A]

set_option maxHeartbeats 1800000 in
theorem unit_prices (hG : Growth ν ξ H) (hμ : 0 ≤ M)
    (hs : Contact.Sources ν K g mark β q l F b P N α C₁ M)
    (hc : ∀ s n, Consistent U s n)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hex : Contact.Expenses K (fun j => shell m g (thickness 4 j)) mark q U l F b P N α C₁)
    (hC : C₁ ≤ C) (hr : Whitney.Mark.History K g F b α C) :
    ∃ E ≥ (1:ℝ), ∀ k : ℕ, ∃ d : ℕ, ∀ᶠ s in l,
      ∀ t, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
      ∀ x, ‖x‖ ≤ 1 → ∀ u, Magnetic.Word.Geometry.Ready α t j u →
        Units U mark s j k x (Contact.marks b t j u) E := by
  obtain ⟨B,_,hmark⟩ := Expense.marker_bound mark
  obtain ⟨γ,hγ,hden⟩ := Whitney.Mark.upper hr hG hμ hs hc he hex hC
  obtain ⟨d₀,h₀⟩ := eventually_atTop.mp (Leaf.absorb one_pos B)
  refine ⟨2+γ,by linarith only [hγ],fun k => ?_⟩
  obtain ⟨d,hd⟩ := hden 1 one_pos k
  refine ⟨max d d₀,?_⟩
  filter_upwards [hd] with s hv t ht j hj hj' x hx u hu
  exact original_bound (hc s _) (fun i z => (hmark i z).trans (h₀ j (by omega)))
    (hv t ht j hj (by omega) x hx u hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
