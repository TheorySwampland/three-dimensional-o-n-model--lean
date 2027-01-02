module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Unit.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Cost

/-! Keep the inverse pair price and its translation on exactly the same family of measured references. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1850000
set_option maxRecDepth 4096

open Filter Finset Asymptotics WordJet PowerSeries Critical Reference
open Meet (PositiveScale depth window)
open Meet.Weight (Room)
open TreeJet (Baseline Consistent Production late late_high)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Positive (Range divisor)
open Lag.Recenter (room room_positive included)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {mark : Fin 2 → A → ℝ}
    {m D : ℕ} {g : Filter ℕ} {w : ℕ → ℝ} {N : ℕ → ℕ} {δ : ℕ → X}

def Invoice (g : Filter ℕ) (N : ℕ → ℕ) (m : ℕ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∃ M ≥ (0:ℝ), ∀ k : ℕ, ∀ a > (0:ℝ), ∀ᶠ z in late g N,
    ∀ x, ‖x‖ ≤ 1 → ∀ n, Range m z.2 n →
      testNorm k (Arm.test a k z.2) (divisor mark U z.1 (-(z.2:ℤ)) x n) ≤ exp (M*z.2)

def Switched (g : Filter ℕ) (w : ℕ → ℝ) (δ : ℕ → X) (m : ℕ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ D ≥ 1, ∀ R : ℕ, ∀ᶠ k : ℕ in atTop, ∀ᶠ s in g,
    let j := depth w D s
    ∀ n, Range m j n → ∀ y, ‖y‖ ≤ w s →
      |WordJet.read k (divisor mark U s (-(j:ℤ)) (δ s+y) n) -
        WordJet.read k (divisor mark U (s+1) (-(j:ℤ)) y n)| ≤ w s^R

variable [Nonempty A] [MeasurableSpace A]
    {ν : State} {K : Channel (width m) A} {ξ H : ℝ}
    {q : ℕ → ℤ → Letters A} {P : ℕ → ℝ}

theorem invoices (hw : PositiveScale g w) (ht : Tendsto (· + 1) g g) (hd : δ =O[g] w)
    (h₀ : Room g w P N) (h₁ : Room g w (P ∘ (· + 1)) (N ∘ (· + 1)))
    (hs : Sparse g w δ K U) (ha : Growth ν ξ H) (hm : 1 < width m)
    (hc : Meet.Mixing.Interior K) (hp : Production g N K U)
    (hb : ∀ s t, Baseline U s t) (hco : ∀ s t, Consistent U s t)
    (he : ∀ s t S, Profile.base ∘ Profile.test U s t (S := S) = Meet.Mixing.mean (q s t) S)
    (hq : Unit.Quote ν mark q U g N m) :
    Invoice g N m mark U ∧ Switched g w δ m mark U := by
  constructor
  · obtain ⟨M,hM,h⟩ := hq
    refine ⟨Unit.cap m H M,(Unit.cap_pos ..).le,?_⟩
    intro k a hh
    filter_upwards [h k a hh,late_high.eventually (eventually_ge_atTop 1)] with z hz hj x hx n hn
    obtain ⟨L,hL,hh⟩ := hz
    exact (Unit.paid (K := K) ha hM hL hj hn (hco _ _) (he _ _) (hh x hx n hn)).2.2
  intro D hD R
  simpa only [one_mul,WordJet.read] using
    Whitney.divisors hw ht hd h₀ h₁ hs ha hm hc hp hb hco he hq D hD R 1 one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
