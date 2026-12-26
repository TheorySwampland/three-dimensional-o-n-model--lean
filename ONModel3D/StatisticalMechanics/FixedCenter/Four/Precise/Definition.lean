module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Read
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Prediction

/-! Effective intensity up to a given scan. The actual entrance frequencies suffice,
including when earlier decisions have used the same tape. See center/sequence.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open Moderate Scan MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R)

abbrev Table (T : Type) (R : ℕ) (N : ℕ+) :=
  T → Tape T R → (Vertex T → Spin N) → ℝ

def avg (f : Table T R N) : ℝ :=
  (Fintype.card T : ℝ)⁻¹ * ∑ x, ∑ ω, pathMass P.p ω * mean H (f x ω)

/-- A weight observable at the time of the decision. -/
structure Weight (j : Fin R) (w : Table T R N) : Prop where
  measurable : ∀ x ω, Measurable (w x ω)
  nonneg : ∀ x ω σ, 0 ≤ w x ω σ
  le_one : ∀ x ω σ, w x ω σ ≤ 1
  known : ∀ x ω σ τ,
    (∀ i ∈ pre hab H P ω (P.atSite j x) σ, spinProj a b (σ i) = spinProj a b (τ i)) →
      w x ω τ = w x ω σ

open Classical in
def entrance (j : Fin R) : Table T R N := fun x ω σ =>
  if enter hab H P ω σ (P.atSite j x) then 1 else 0

def intensity (j : Fin R) : ℝ :=
  ∑ r ∈ Finset.Iic j, P.p r * Real.sqrt (avg H P (entrance hab H P r))

variable {k : ℕ} {β : ℝ}

/-- An arbitrary admissible site signal has a small weighted squared prediction error. -/
def Estimate (β C : ℝ) : Prop :=
  ∀ {R k : ℕ} {s h v : ℝ}, 0 ≤ s → s ≤ 1 → 0 < h → h ≤ 1 → 0 < v → v ≤ 1 →
    Record.ripple N k h ≤ v → (s + h) ^ 2 ≤ Real.sqrt v →
    ∀ (P : Plan (DyadicTorus k) R), P.Valid → ∀ j,
    intensity hab (dyadicAction β a b k s h) P j ≤ v →
    ∀ (w : Table (DyadicTorus k) R N), Weight hab (dyadicAction β a b k s h) P j w →
    ∀ F ∈ Record.readings hab,
      avg (dyadicAction β a b k s h) P (fun x ω σ => w x ω σ *
        (look hab (dyadicAction β a b k s h) (fun τ => F (Record.lower τ x))
          (pre hab (dyadicAction β a b k s h) P ω (P.atSite j x) σ) σ -
            ∫ η, F (η x) ∂Record.lattice β a b k s h) ^ 2) ≤
      C * (1 + Real.log v ^ 2) * Real.sqrt v *
        Real.sqrt (avg (dyadicAction β a b k s h) P w)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
