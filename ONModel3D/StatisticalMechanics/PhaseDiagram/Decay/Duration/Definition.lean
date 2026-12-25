module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Label

/-! Tables of windowed labels, the arm masses and the mean time of one arm,
non-gaussianity/summable/duration.md and group.md. A positive label is a finite
nonnegative combination of the coordinates `z x`, a negative label is the conjugate
of such a combination. The mean time of an arm is read from the traceless second
moment in a third colour, by the rotation Ward identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+}

abbrev Window := Site →₀ ℝ

/-- The windowed coordinate `∑ x, w x * z x`. -/
def window (i j : Fin N) (w : Window) (σ : SpinConfiguration N) : ℂ :=
  w.sum fun x a => (a : ℂ) * coord i j (σ x)

/-- The product of positive windows `P` and negative windows `M`, the multilinear
extension of `Growth.labels`. -/
def spread (i j : Fin N) (P M : Multiset Window) (σ : SpinConfiguration N) : ℂ :=
  (P.map fun w => window i j w σ).prod *
    (M.map fun w => starRingEnd ℂ (window i j w σ)).prod

/-- The mean of a table of windows, the multilinear extension of `Growth.table`. -/
def windowed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P M : Multiset Window) : ℝ :=
  (∫ σ, spread i j P M σ ∂ν.toMeasure).re

/-- The unit window at a site. -/
def unit (x : Site) : Window := Finsupp.single x 1

@[simp] theorem window_unit (i j : Fin N) (x : Site) (σ : SpinConfiguration N) :
    window i j (unit x) σ = coord i j (σ x) := by
  simp [window, unit]

/-- On unit windows this is the shared table of sites. -/
theorem windowed_unit (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P M : Multiset Site) :
    windowed i j ν (P.map unit) (M.map unit) = Growth.table i j ν P M := by
  simp only [windowed, spread, Growth.table, Growth.labels, Multiset.map_map,
    Function.comp_def, window_unit]

/-- The two-point function of two windows. -/
def two (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (v w : Window) : ℝ :=
  windowed i j ν {v} {w}

/-- The table of `k` positive labels at the origin against `h` negative labels `U` and
`k - h` negative labels `W`. -/
def row (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W U : Window) (k h : ℕ) : ℝ :=
  windowed i j ν (Multiset.replicate k (unit 0))
    (Multiset.replicate h U + Multiset.replicate (k - h) W)

/-- The arm mass `A k`. -/
def arm (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k : ℕ) : ℝ :=
  row i j ν W 0 k 0 / k.factorial

/-- The rate `λ x` of a single end at `x`. -/
def visit (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k : ℕ)
    (x : Site) : ℝ :=
  row i j ν W (unit x) k 1 / (k.factorial * arm i j ν W k)

/-- The mean time at `x` of the first of `k` arms, normalized by the arm mass. -/
def stay (i j m : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k : ℕ)
    (x : Site) : ℝ :=
  2 * (∫ σ, spread i j (Multiset.replicate k (unit 0)) (Multiset.replicate k W) σ *
    ((‖coord i j (σ x)‖ ^ 2 / 2 - (σ x).val m ^ 2 : ℝ) : ℂ) ∂ν.toMeasure).re /
    (k * k.factorial * arm i j ν W k)

/-- The table `C S` of reconnect/exchange.md: every label has a fixed sign, the positive
labels inside `S` and the negative labels outside `S` are present, and `D`, `E` is the
common background. -/
def choice {L : Type} [Fintype L] [DecidableEq L] (i j : Fin N)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (w : L → Window) (s : L → Bool)
    (D E : Multiset Window) (S : Finset L) : ℝ :=
  windowed i j ν (D + (S.filter fun l => s l = true).val.map w)
    (E + (Sᶜ.filter fun l => s l = false).val.map w)

/-- The exchange of one label with constant one, reconnect/exchange.md (1). -/
def RootExchange (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (w : L → Window) (s : L → Bool)
    (D E : Multiset Window) (A : Finset L), (∀ l, 0 ≤ w l) → (∀ v ∈ D, 0 ≤ v) →
    (∀ v ∈ E, 0 ≤ v) → A.card = Aᶜ.card →
    let C := choice i j ν w s D E
    let B := Aᶜ
    ∀ a ∈ A, √(C A * C B) ≤ ∑ b ∈ B, √(C (insert b (A.erase a)) * C (insert a (B.erase b)))

/-- The extraction of a group of positive labels, summable/group.md (1). -/
def GroupExtraction (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (Y : L → Window) (H G : Multiset Window),
    (∀ l, 0 ≤ Y l) → (∀ v ∈ H, 0 ≤ v) → (∀ v ∈ G, 0 ≤ v) →
    Fintype.card L = H.card + G.card →
    windowed i j ν (H + G) (Finset.univ.val.map Y) ≤ 2 ^ Fintype.card L *
      ∑ J ∈ Finset.powersetCard H.card (Finset.univ : Finset L),
        windowed i j ν H (J.val.map Y) * windowed i j ν G (Jᶜ.val.map Y)

/-- The interlacing at a multiple point, summable/group.md (2). -/
def RootInterlacing (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (W U : Window) (k h : ℕ), 0 ≤ W → 0 ≤ U → 2 ≤ k → 1 ≤ h → h ≤ k →
    0 < arm i j ν W k → 0 < arm i j ν W (k - 1) →
    k.choose h * (row i j ν W U k h / row i j ν W U k 0) ≤
      k * (row i j ν W U k 1 / row i j ν W U k 0) *
        ((k - 1 : ℕ) * (row i j ν W U (k - 1) 1 / row i j ν W U (k - 1) 0)) ^ (h - 1) /
          (h - 1).factorial

/-- The row bound for equal positive labels, plateau/row.md. -/
def RowBound (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (v : Window) (M : Multiset Window), 0 ≤ v → (∀ w ∈ M, 0 ≤ w) →
    windowed i j ν (Multiset.replicate M.card v) M ≤
      M.card.factorial * (M.map fun w => two i j ν v w).prod

/-- The alternating cuts of the first arm, summable/duration.md (3). -/
def CutBound (i j m : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (W a : Window) (k l : ℕ), 0 ≤ W → 0 ≤ a → 1 ≤ k → 0 < arm i j ν W k →
    (a.sum fun x t => t * stay i j m ν W k x) ^ (2 * l) ≤
      (2 * l).factorial / arm i j ν W k *
        (∫ σ, spread i j (Multiset.replicate k (unit 0)) (Multiset.replicate k W) σ *
          ((‖a.sum fun x t => (t : ℂ) * coord i j (σ x) ^ 2‖ ^ (2 * l) : ℝ) : ℂ) ∂ν.toMeasure).re

/-- The moments of the second charge at one scale, reconnect/power.md (2). -/
def DoubleMoment (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (C : ℝ) (B R : ℕ) :
    Prop :=
  ∀ (f : Site → ℂ) (p : ℕ), 1 ≤ p →
    ∫ σ, ‖∑ x ∈ box R, f x * coord i j (σ x) ^ 2‖ ^ (2 * p) ∂ν.toMeasure ≤
      (C * p ^ B) ^ (2 * p) * ((R : ℝ) ^ 3 * double i j ν R ^ 2 * ∑ x ∈ box R, ‖f x‖ ^ 2) ^ p

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
