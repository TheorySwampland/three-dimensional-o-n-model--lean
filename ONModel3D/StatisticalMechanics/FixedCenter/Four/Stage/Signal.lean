module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Tower
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Average

/-! Boundedness and observability of the predictions before a visit.
The selectors below therefore qualify as weights in the information bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage

open Moderate Scan Precise
open Moderate.Variance (Tame tame_look tame_const)
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)
open scoped Classical

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}

theorem tame_mul {I : Type} {f g : (I → Spin N) → ℝ} (hf : Tame f) (hg : Tame g) :
    Tame fun σ => f σ * g σ := by
  obtain ⟨x, hx⟩ := hf.2
  obtain ⟨y, hy⟩ := hg.2
  refine ⟨hf.1.mul hg.1, x*y, fun σ => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hx σ) (hy σ) (abs_nonneg _) ((abs_nonneg _).trans (hx σ))

theorem tame_sub {I : Type} {f : (I → Spin N) → ℝ} (hf : Tame f) (t : ℝ) :
    Tame fun σ => f σ - t := by
  simpa only [sub_eq_add_neg] using hf.add (tame_const (-t))

structure Observation (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ)
    (P : Plan T R) (j : Fin R) (c : Fin N) : Prop where
  cont : Continuous H
  valid : P.Valid
  point : ∀ x ω σ, 0 ≤ X hab H P j x ω σ ∧ X hab H P j x ω σ ≤ 1 ∧
    X hab H P j x ω σ ^ 4 ≤ A hab H P j x ω σ ∧ 0 ≤ Z hab H P j c x ω σ

structure Signal (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R)
    (j : Fin R) (F : Table T R N) : Prop where
  tame : ∀ x ω, Tame (F x ω)
  known : ∀ x ω σ τ,
    (∀ i ∈ pre hab H P ω (P.atSite j x) σ, spinProj a b (σ i) = spinProj a b (τ i)) →
      F x ω τ = F x ω σ

theorem signal_look (hab : a ≠ b) (hH : Continuous H) (P : Plan T R) (j : Fin R)
    (F : T → (Vertex T → Spin N) → ℝ) (hf : ∀ x, Continuous (F x)) :
    Signal hab H P j (fun x ω σ => look hab H (F x) (pre hab H P ω (P.atSite j x) σ) σ) := by
  refine ⟨fun x ω => tame_look hab hH (hf x) (levels_pre hab H P ω _ hH), ?_⟩
  intro x ω σ τ hs
  rw [adapted_pre hab H P ω _ σ τ hs]
  exact Record.known_look hab σ τ hs

theorem signal_X (hab : a ≠ b) (hH : Continuous H) (P : Plan T R) (j : Fin R) :
    Signal hab H P j (X hab H P j) :=
  signal_look hab hH P j (fun x => coordinate (.inr x) a)
    (fun _ => Variance.continuous_coordinate _ _)

theorem signal_A (hab : a ≠ b) (hH : Continuous H) (P : Plan T R) (j : Fin R) :
    Signal hab H P j (A hab H P j) :=
  signal_look hab hH P j (fun x τ => (τ (.inr x)).val a ^ 2 - (τ (.inr x)).val b ^ 2)
    (fun _ => by fun_prop)

theorem signal_Z (hab : a ≠ b) (hH : Continuous H) (P : Plan T R) (j : Fin R) (c : Fin N) :
    Signal hab H P j (Z hab H P j c) := by
  have hg := signal_look hab hH P j
    (fun x τ => (τ (.inr x)).val b ^ 2 - (τ (.inr x)).val c ^ 2) (fun _ => by fun_prop)
  have hy := signal_look hab hH P j (fun x => coordinate (.inr x) c)
    (fun _ => Variance.continuous_coordinate _ _)
  refine ⟨fun x ω => (hg.tame x ω).add ((hy.tame x ω).sq.const_mul 2), ?_⟩
  intro x ω σ τ hs
  exact congrArg₂ (· + ·) (hg.known x ω σ τ hs)
    (congrArg (fun y : ℝ => 2 * y^2) (hy.known x ω σ τ hs))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage
end
