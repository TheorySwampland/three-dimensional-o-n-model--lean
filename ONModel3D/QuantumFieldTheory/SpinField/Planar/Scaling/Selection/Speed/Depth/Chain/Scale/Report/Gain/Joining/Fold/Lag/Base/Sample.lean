module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Conclusion
import Mathlib.Tactic.Positivity

/-! Use the common lower law, at its actual physical time, for both the sparse observation and the cost of the charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base

open Filter Finset PowerSeries Reference WordJet
open Real (exp)
open scoped Classical Topology

variable {j K k i s h d n m : ℕ} {M D A₀ ε C₀ : ℝ}
open TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ}
    {L : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {S : Finset Site} {x y : X} {a : Fin 2 → A → ℝ} {u : List Signal.Mark}
open Critical Network
open Network.Flow.Mark (Book)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {κ : Type} [Fintype κ]
    {F : Flow.Frame κ} {b : Book κ} {q : ℕ × ℕ → Letters A}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → (↥(box (j^2)) → A) → Direction}

def measured (F : Flow.Frame κ) (b : Book κ) (a : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X)
    (V : ∀ (_ : ℕ) (j : ℕ), X → X → (↥(box (j^2)) → A) → Direction) :=
  Axis.field F b (fun s j u => insertMarked a U s j u (V s j))

structure Sample (l : Filter ℕ) (T : ℕ → ℕ) (L : Channel (width m) A) (a : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (q : ℕ × ℕ → Letters A)
    (V : ∀ (_ : ℕ) (j : ℕ), X → X → (↥(box (j^2)) → A) → Direction) (k : ℕ) : Prop where
  price : Production l T L U
  baseline : ∀ s t, Baseline U s t
  actual : ∀ (z : ℕ × ℕ) S v, Selection.Path.origin (U (-(z.2:ℤ)) S v z.1) = entries (q z) S v
  hom : ∀ z, Homogeneous (q z)
  floor : ∃ d₀ : ℕ, ∃ Z ≥ (0:ℝ), ∀ᶠ z : ℕ × ℕ in late l T, ∀ d ≥ d₀, Panel.RealLeg (q z) a d (Z*d)
  charge : ∀ ε > (0:ℝ), ∀ᶠ z : ℕ × ℕ in late l T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
    Potential.Posterior.Envelope (q z) k 2 (exp (ε*z.2)) (V z.1 z.2 x y)

theorem beyond (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C ≤ exp (ε*j) :=
  (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε)).eventually_ge_atTop C

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem fare (a : Fin 2 → A → ℝ) (F : Flow.Frame κ) (k : ℕ) (Z : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      let M := exp (ε*j)
      2 ≤ M ∧ Profile.rootCost k ≤ M ∧ (k:ℝ)+1 ≤ M ∧ weight F ≤ M ∧
      (∀ i v, |a i v| ≤ M) ∧ Z*F.ends.unit.val ≤ M := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ i v, |a i v| ≤ exp (ε*j) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => beyond hε _
  filter_upwards [beyond hε 2,beyond hε (Profile.rootCost k),beyond hε ((k:ℝ)+1),
    beyond hε (weight F),h,beyond hε (Z*F.ends.unit.val)] with j ha hb hc hd ht hz
  exact ⟨ha,hb,hc,hd,ht,hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
