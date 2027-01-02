module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Read.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Matrix
import Mathlib.Tactic.Positivity

/-! A single bounded table contains the two-sided clock and all nonnegative shell lengths. Every finite observation reads its actual coefficients on a common growing window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {ρ σ : ℝ}

abbrev Index (P : Type) := ℤ × P × ℕ
abbrev Trace (X P : Type) := ℕ → ℕ → X → ℤ → P → ℕ → Direction

def fee (ρ σ : ℝ) (a : ℤ) (j : ℕ) := ρ^a.natAbs * σ^j

def lift (P : Type) [MeasurableSpace P] (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (hσ : σ ∈ Set.Ioo (0:ℝ) 1) :
    Table.Map (P × ℕ) →L[ℝ] Table.Map (Index P) := by
  have hm : Measurable (fun b : Index P => fee ρ σ b.1 b.2.2) :=
    ((measurable_of_countable (fun i : ℤ => ρ^i.natAbs)).comp measurable_fst).mul
      ((measurable_from_nat (f := fun j => σ^j)).comp (measurable_snd.comp measurable_snd))
  refine Flow.pullback Prod.snd measurable_snd _ hm zero_le_one fun b => ?_
  rw [fee,abs_of_pos (mul_pos (pow_pos hρ.1 _) (pow_pos hσ.1 _))]
  exact (mul_le_of_le_one_right (pow_nonneg hρ.1.le _)
    (pow_le_one₀ hσ.1.le hσ.2.le)).trans (pow_le_one₀ hρ.1.le hρ.2.le)

theorem lift_apply (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hσ : σ ∈ Set.Ioo (0:ℝ) 1)
    (Z : Table.Map (P × ℕ)) (a : ℤ) (p : P) (j : ℕ) :
    lift P hρ hσ Z (a,p,j) = fee ρ σ a j * Z (p,j) := rfl

def Reads (l : Filter ℕ) (w : ℕ → ℝ) (ρ σ : ℝ)
    (A : Family ℕ X (Table.Map (Index P))) (T : Trace X P) : Prop :=
  ∀ B : ℝ, ∀ᶠ s in l, ∀ n i, i ≤ n → ∀ (x : X) (a : ℤ) (p : P) (j : ℕ),
    |(a:ℝ)| ≤ B * window w s → (j:ℝ) ≤ B * window w s →
    A s i (fun _ => x) (a,p,j) = fee ρ σ a j * coeff i (T s n x a p j)

def Record (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X)
    (q : Family ℕ X (Table.Map F.Tone))
    (K : Table.Map F.Tone → Table.Map (P × ℕ)) (T : Trace X P) : Prop :=
  ∀ {ρ σ : ℝ} (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hσ : σ ∈ Set.Ioo (0:ℝ) 1),
    ∃ A Z : Family ℕ X (Table.Map (Index P)), BoundedCoeff l A ∧
      Evaluates l w q (fun z => lift P hρ hσ (K z)) Z ∧
      Modulo l w v A Z ∧ Reads l w ρ σ A T

theorem Record.congr {K K' : Table.Map F.Tone → Table.Map (P × ℕ)} {T T' : Trace X P}
    (h : Record l w v q K T) (hk : ∀ z, K z = K' z)
    (ht : ∀ s n x a p j, T s n x a p j = T' s n x a p j) : Record l w v q K' T' := by
  rw [← funext hk,← funext fun s => funext fun n => funext fun x =>
    funext fun a => funext fun p => funext (ht s n x a p)]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
