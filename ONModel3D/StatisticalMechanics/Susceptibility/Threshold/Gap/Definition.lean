module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Sequence

/-! Use the gap of the extracted law only. The coarse power in
`Controlled` is fixed before taking limits. The channel and its
strict gap are chosen together, after extraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap

open Filter Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Extracts (R : ℕ → Row E) (s : Rate) (J : ℕ → ℕ) (test : ℕ → E → Prop) : Prop :=
  ∀ (i k : ℕ → ℕ) (V W : ℕ → E) (b : ℝ),
    Tendsto i atTop atTop → Tendsto k atTop atTop →
    (∀ n, s.t ≤ k n ∧ k n ≤ J (i n)) →
    (∀ n, test (i n) (V n)) →
    (∀ n, (R (i n)).Controlled s (V n) (W n) (k n)) →
    (∀ n, ‖(R (i n)).P (k n) (W n)‖ = 1) →
    0 < b → b < s.B → Ratios R i k b →
    ∃ (v : ℕ → ℕ) (q : ℝ) (p : Channel b q) (w : ℕ → p.F) (loss : ℕ) (l : Filter ℕ),
      StrictMono v ∧ 1 < q ∧ Matches R (i ∘ v) (k ∘ v) (W ∘ v) p w loss l

structure Input (R : ℕ → Row E) (s : Rate) (J : ℕ → ℕ) (test : ℕ → E → Prop) : Prop where
  history : ∀ᶠ i in atTop, (R i).History s (J i)
  norm : ∀ᶠ i in atTop, ∀ V, test i V → ‖V‖ ≤ s.M
  reference : Reference R s J
  extracts : Extracts R s J test

/-- Only the extra decay factor changes. In particular the projection
operators, tests, starting index, and reference estimates stay fixed. -/
def rate (s : Rate) (q : ℝ) (hq : 1 < q) : Rate := { s with q, extra := hq }

variable {R : ℕ → Row E} {s : Rate} {J : ℕ → ℕ} {test : ℕ → E → Prop}

/-- A record that is eventually valid with each fixed weight greater
than one. The starting index of the valid tail may depend on that weight. -/
def Stable (u : Run R s J test) : Prop :=
  ∀ (q : ℝ) (hq : 1 < q), ∀ᶠ n in atTop,
    (R (u.i n)).Record (rate s q hq) (u.V n) (u.k n) ∧
    1 ≤ q^(u.k n) * (R (u.i n)).error (u.V n) (u.k n)

theorem Stable.restrict {u : Run R s J test} (h : Stable u)
    (v : ℕ → ℕ) (hv : StrictMono v) : Stable (u.restrict v hv) :=
  fun q hq => hv.tendsto_atTop.eventually (h q hq)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap
end
