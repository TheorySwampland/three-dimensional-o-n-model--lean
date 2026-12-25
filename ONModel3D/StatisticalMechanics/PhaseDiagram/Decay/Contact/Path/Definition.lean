module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Input
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Measure

/-! One ordinary bridge of a finite ferromagnetic graph with `N` components, read
with its actual times, traceaxis/active.md (4). The state is the table `q` of the
squared radii that are left. Loops of the graph are constant on the unit spheres
and are removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open MeasureTheory
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge hiding Graph

variable {I E : Type}

/-- The graph with its loops removed. -/
def graph [DecidableEq I] (u v : E → I) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) : Bridge.Graph I E where
  left := u
  right := v
  coupling e := if u e = v e then 0 else J e
  nonneg e := by split_ifs; exacts [le_rfl, hJ e]

/-- The box of admissible tables. -/
def Inside (q : I → ℝ) : Prop := 0 ≤ q ∧ q ≤ 1

/-- The nearest admissible table. -/
def clip (q : I → ℝ) : I → ℝ := fun x => max 0 (min 1 (q x))

theorem clip_eq {q : I → ℝ} (h : Inside q) : clip q = q := by
  funext x
  rw [clip, min_eq_right (show q x ≤ 1 from h.2 x), max_eq_right (show 0 ≤ q x from h.1 x)]

theorem clip_inside (q : I → ℝ) : Inside (clip q) :=
  ⟨fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩

/-- The law of the table left by a chain from `a` to `b`, before the terminal weight. -/
def trace [Fintype E] [DecidableEq I] (g : Bridge.Graph I E) (a b : I) (q : I → ℝ) : Measure (I → ℝ) :=
  (Walk.paths g a b (initial (clip q))).map fun h => h 0

/-- Half the number of components. -/
def half (N : ℕ+) : ℝ := (N : ℝ) / 2

variable [Fintype I] [Fintype E]

/-- The Jacobian `∏ x, q x ^ (N / 2 - 1)`. -/
def jacobian (N : ℕ+) (q : I → ℝ) : ℝ := ∏ x, q x ^ (half N - 1)

/-- The weight `H q` of the table `q` in the field `t * sqrt 2` along the window. -/
def weight {N : ℕ+} (g : Bridge.Graph I E) (i : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ)
    (q : I → ℝ) : ℝ :=
  jacobian N q * ∫ σ, Real.exp (exchange g.left g.right (g.weaken q) σ +
    t * √2 * ∑ x ∈ S, f x * (√(q x) * (σ x).val i)) ∂LeeYang.prior I N

/-- The relative weight `R t` of the field on the table `q`. -/
def ratio {N : ℕ+} (g : Bridge.Graph I E) (i : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ)
    (q : I → ℝ) : ℝ :=
  weight g i S f t q / weight g i S f 0 q / (weight g i S f t 1 / weight g i S f 0 1)

variable [DecidableEq I]

/-- The law `Π 1` of the table left by one bridge between two copies of the window. -/
def bridge {N : ℕ+} (g : Bridge.Graph I E) (i : Fin N) (S : Finset I) (f : I → ℝ) : Measure (I → ℝ) :=
  ∑ a ∈ S, ∑ b ∈ S, ENNReal.ofReal (f a * f b / weight g i S f 0 1) •
    (trace g a b 1).withDensity fun q => ENNReal.ofReal (weight g i S f 0 q)

/-- The centered function of one time. -/
def centered (N : ℕ+) (T : ℝ) : ℝ := T - (half N + 2) / 2 * T ^ 2

/-- The reading `S` of the times at the sites of `B`. -/
def reading (N : ℕ+) (B : Finset I) (q : I → ℝ) : ℝ := ∑ x ∈ B, centered N (1 - q x)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
