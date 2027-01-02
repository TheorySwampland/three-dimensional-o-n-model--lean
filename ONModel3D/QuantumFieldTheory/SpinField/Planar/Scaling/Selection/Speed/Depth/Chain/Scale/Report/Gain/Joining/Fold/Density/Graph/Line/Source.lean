module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Evaluation
import Mathlib.Tactic.Ring

/-! A clock table is only read inside its measured time range. Recover its time discount and its original normalization after selecting the required row. -/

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

variable {J : ℕ → ℝ} {g : Q → ℤ} {u : Q → ℝ}
    {K : Table.Map F.Tone → Q → ℝ} {T : ℕ → ℕ → X → Q → Direction}

def Source (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X) (q : Family ℕ X (Table.Map F.Tone))
    (g : Q → ℤ) (u : Q → ℝ) (K : Table.Map F.Tone → Q → ℝ)
    (T : ℕ → ℕ → X → Q → Direction) : Prop :=
  ∀ {ξ : ℝ}, ξ ∈ Set.Ioo (0:ℝ) 1 →
    ∃ (A Z : Family ℕ X (Table.Map Q)) (W : Table.Map F.Tone → Table.Map Q),
      BoundedCoeff l A ∧ Evaluates l w q W Z ∧ Modulo l w v A Z ∧
      (∀ z i, W z i = (ξ^(g i).natAbs * u i) * K z i) ∧
      ∀ B : ℝ, ∀ᶠ s in l, ∀ n i, i ≤ n → ∀ x b, |(g b:ℝ)| ≤ B * window w s →
        A s i (fun _ => x) b = (ξ^(g b).natAbs * u b) * coeff i (T s n x b)

def select (f : Index P → Q) (g : Q → ℤ) (u : Q → ℝ) (m : P × ℕ → ℝ)
    (ρ σ ξ : ℝ) (b : Index P) :=
  (fee ρ σ b.1 b.2.2 * m b.2) / (ξ^(g (f b)).natAbs * u (f b))

omit [MeasurableSpace P] [MeasurableSpace Q] in
theorem select_cancel {f : Index P → Q} {m : P × ℕ → ℝ} {ξ : ℝ}
    (hξ : 0 < ξ) (hu : ∀ q, 0 < u q) (b : Index P) (x : ℝ) :
    select f g u m ρ σ ξ b * ((ξ^(g (f b)).natAbs * u (f b)) * x) =
      fee ρ σ b.1 b.2.2 * (m b.2 * x) := by
  rw [select,← mul_assoc,div_mul_cancel₀ _ (mul_pos (pow_pos hξ _) (hu _)).ne',mul_assoc]

omit [MeasurableSpace P] [MeasurableSpace Q] in
theorem select_cost (f : Index P → Q) (g : Q → ℤ) (m : P × ℕ → ℝ) {ξ c C : ℝ}
    (hξ : 0 < ξ) (hu : ∀ q, 0 < u q) (hc : 0 ≤ c)
    (hm : ∀ b, |m b.2| ≤ C * u (f b))
    (hρ : 0 < ρ) (hσ : 0 < σ)
    (hp : ∀ a p j, fee ρ σ a j ≤ c * ξ^(g (f (a,p,j))).natAbs) (b : Index P) :
    |select f g u m ρ σ ξ b| ≤ c * C := by
  obtain ⟨a,p,j⟩ := b
  have hb : 0 < fee ρ σ a j := mul_pos (pow_pos hρ _) (pow_pos hσ _)
  have hd : 0 < ξ^(g (f (a,p,j))).natAbs * u (f (a,p,j)) := mul_pos (pow_pos hξ _) (hu _)
  rw [select,abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_mul,abs_of_pos hb]
  exact (mul_le_mul (hp a p j) (hm _) (abs_nonneg _) (mul_nonneg hc (pow_nonneg hξ.le _))).trans_eq
    (mul_mul_mul_comm _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
