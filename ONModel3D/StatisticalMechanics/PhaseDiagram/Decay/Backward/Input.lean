module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Interlace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Rayleigh
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Still

/-! The statements used by reconnect/backward.md (2), (3) from the comparison of two
scales: the averaged double mark (4) with the size of the second arm mass, the lower bound
of the second charge on the inner shell and the six-label bound (5). They are stated for
the outer windows of `Combine.IsShell` at distant ends of a still interval with almost
equal second charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open Filter MeasureTheory
open Duration (unit windowed arm)
open Ratio (relative)
open Combine (IsShell Still)
open Tensor (point)

variable {N : ℕ+}

/-- The sites whose distance to the origin lies between `a * R` and `b * R`. -/
def shell (a b : ℝ) (R : ℕ) : Finset Site :=
  open Classical in (box (⌈b⌉₊ * R)).filter fun x => a ≤ ‖point R x‖ ∧ ‖point R x‖ ≤ b

/-- A statement on two scales holds for all late, distant ends of a still interval with
almost equal second charges. -/
def Paired (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (Q : ℕ → ℕ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ M n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ m + M, Still i j ν κ m n →
    |relative i j ν n / relative i j ν m - 1| ≤ δ → Q m n

theorem Paired.and {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {Q Q' : ℕ → ℕ → Prop} (h : Paired i j ν Q) (h' : Paired i j ν Q') :
    Paired i j ν fun m n => Q m n ∧ Q' m n := by
  obtain ⟨δ, hδ, κ, hκ, M, n₀, h⟩ := h
  obtain ⟨δ', hδ', κ', hκ', M', n₁, h'⟩ := h'
  refine ⟨min δ δ', lt_min hδ hδ', min κ κ', lt_min hκ hκ', max M M', max n₀ n₁,
    fun m hm n hn hs hu => ⟨?_, ?_⟩⟩
  · exact h m ((le_max_left _ _).trans hm) n (by omega) (hs.mono (min_le_left _ _) le_rfl)
      (hu.trans (min_le_left _ _))
  · exact h' m ((le_max_right _ _).trans hm) n (by omega) (hs.mono (min_le_right _ _) le_rfl)
      (hu.trans (min_le_right _ _))

/-- The averaged double mark in the presence of two, three or four arms,
reconnect/backward.md (4) from replica/reserve.md (1). -/
def DoubleMark (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Paired i j ν fun m n => ∀ w, IsShell i j ν a b C (2 ^ n) w →
    ∀ k ∈ Finset.Icc 2 4, ∑ y ∈ shell a b (2 ^ m),
      |twice i j ν w k y / (relative i j ν m * arm i j ν w k) - 1| ≤ ε * (shell a b (2 ^ m)).card

/-- The second arm mass has the size of the second charge, reconnect/backward.md (6). -/
def SecondArm (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) : Prop :=
  Paired i j ν fun m n => ∀ w, IsShell i j ν a b C (2 ^ n) w →
    relative i j ν m / 2 ≤ arm i j ν w 2

/-- The second charge on the inner shell, the lower half of reconnect/backward.md (5), first
line. -/
def ShellLower (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b : ℝ) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ᶠ m : ℕ in atTop, ∀ y ∈ shell a b (2 ^ m),
    e * double i j ν (2 ^ m) ^ 2 ≤ charge i j 2 ν y

/-- The ratio of the radius `R` and the distance, at least one. -/
def ratio (R : ℕ) (x y : Site) : ℝ := R / max 1 (min ‖x - y‖ R)

/-- Three double labels and two far legs, the second line of reconnect/backward.md (5). -/
def SixLabel (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) : Prop :=
  ∃ ρ : ℝ, 1 < ρ ∧ ρ < 3 / 2 ∧ ∃ K : ℝ, Paired i j ν fun m n =>
    ∀ w, IsShell i j ν a b C (2 ^ n) w → ∀ x ∈ shell a b (2 ^ m), ∀ y ∈ shell a b (2 ^ m),
      windowed i j ν (guard (unit 0) (unit x) 0 2) (guarded (unit y) w 2) ≤
        K * relative i j ν m ^ 3 * axial i j ν (2 ^ m) ^ 2 * ratio (2 ^ m) x y ^ (2 * ρ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
