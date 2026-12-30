module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Spacing

/-! The local input may have one stationary side.
That side supplies reflection symmetry, screening and separation
directly. A physical side supplies the corresponding sensor limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening

open Meet.Reading (record)
open Filter MeasureTheory Reference
open Real
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : ℕ → Letters A} {n K k M z J a : ℕ} {d x τ N C y v ε γ : ℝ}

open Recovery.Letter (Word)
open Carrier.Tier (Route)
open Reflect.Readout (Separated)
open Trace (Ready Fixed Leading Backed ReadLimit Inversion quota)

variable [Nonempty A] {ν : ProbabilityMeasure (SpinConfiguration 2)} {b m i j : ℕ}
    {r : Route A (Word A b)} {η κ α D c L : ℝ} {e : A ≃ A}

/-- The comparison hypotheses on an interval of the two chains. -/
def Available (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : Route A (Word A b))
    (η κ α D : ℝ) (e : A ≃ A) (K : ℕ) (p q : ℕ → Letters A) (d c L : ℝ) : Prop :=
  Ready ν b r η κ e K q ∧
    (Ready ν b r η κ e K p ∨
      (Fixed b r κ α D (p 0) ∧ (∀ i ≤ K, p i = p 0) ∧ Inversion e (p 0) ∧ Separated (p 0) d c L))

def Reads (ν : ProbabilityMeasure (SpinConfiguration 2)) (e : A ≃ A)
    (p q : Letters A) (d y : ℝ) (M : ℕ) : Prop :=
  (ReadLimit ν e p ∨ (Inversion e p ∧ Separated p d (y/2) (5*(M:ℝ)))) ∧ ReadLimit ν e q

theorem Available.lead (h : Available ν r η κ α D e K p q d c L) :
    Leading ν b r η κ α D (fun x => Separated x d c L) K p := by
  rcases h.2 with hp | ⟨hf,he,_,hs⟩
  · exact Or.inl hp.1
  exact Or.inr ⟨hf,he,hs⟩

theorem Available.reads (h : Available ν r η κ α D e K p q d (y/2) (5*(M:ℝ)))
    (hi : i ≤ K) : Reads ν e (p i) (q i) d y M := by
  refine ⟨?_,h.1.2 i hi⟩
  rcases h.2 with hp | ⟨_,he,hf,hs⟩
  · exact Or.inl (hp.2 i hi)
  rw [he i hi]
  exact Or.inr ⟨hf,hs⟩

def Covers (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : Route A (Word A b))
    (η κ α D : ℝ) (y v ε : ℝ) (M a : ℕ) : Prop :=
  ∃ C ≥ (1:ℝ), ∃ J : ℕ, ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ n K : ℕ,
    1 ≤ n ∧ (n:ℝ) ≤ C*(1-log d)^J ∧ (K:ℝ) ≤ C*(1-log d) ∧
    ∀ p q : ℕ → Letters A,
      Leading ν b r η κ α D (fun x => Separated x d (ε/40) ((quota M:ℝ)+1)) K p →
      Backed ν b r η κ K q → (∀ i ≤ K, distance 2 a (p i) (q i) ≤ d) →
      Band p q n K M d y v ε C J ∧ Whole p q n K M d C J

def Wash (ν : ProbabilityMeasure (SpinConfiguration 2)) (e : A ≃ A)
    (γ y v ε : ℝ) (M m : ℕ) : Prop :=
  ∀ C ≥ (1:ℝ), ∀ J : ℕ, ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∀ (p q : ℕ → Letters A) (n K : ℕ), (∀ i ≤ m*K, Reads ν e (p i) (q i) d y M) →
      1 ≤ n → n ≤ inner d y → (2*(n:ℝ)+1)^3 ≤ C*(1-log d)^J →
      d^(-y) ≤ 2*(inner d y:ℝ)+1 →
      (∀ i ≤ m*K, (record (p i) (q i) (box n)).moment 2 ≤ C*(1-log d)^J*d^2) →
      (∀ t < m, ∀ i ≤ t*K, Round p q d y v C (exponent γ y+2*ε*(t:ℝ)) ε n
        (inner d y) (outer d y v) K M i) →
      badMass (record (p 0) (q 0) (box n)) (d^(exponent γ y)) ≤ d^(2*M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening
end
