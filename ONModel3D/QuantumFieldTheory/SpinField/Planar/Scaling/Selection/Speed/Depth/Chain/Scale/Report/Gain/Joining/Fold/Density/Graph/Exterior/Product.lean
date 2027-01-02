module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Solve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Record
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds uniform over the bilinear action. In particular one can insert the discarded operator at a truncation length that moves with the speed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Finset Network Resolve Meet Selection.Path Selection.Path.Series
open Move Secant
open PowerSeries (coeff)
open scoped Classical Topology

variable {X D E P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P] {γ η ρ σ : ℝ} {k d : ℕ} {c : ℕ → ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}

local notation "Col" => D →L[ℝ] E
local notation "Hist" => Both (D →L[ℝ] E)
local notation "Info" => Table.Map (Line.Index P)

set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

variable {H U : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : Family ℕ X H} {Y : Family ℕ X U}

theorem uniform_coeff (ha : BoundedCoeff l A) :
    ∃ a : ℕ → ℝ, (∀ i, 0 < a i) ∧
      ∀ i, ∀ᶠ s in l, ∀ x : X, ‖A s i (fun _ => x)‖ ≤ a i * ‖x‖^i := by
  choose a hp h using fun i => (ha i).exists_pos
  refine ⟨a,hp,fun i => ?_⟩
  filter_upwards [(h i).bound] with s hs x
  rw [norm_one,mul_one] at hs
  exact (Meet.term_bound A i (fun _ => x) s).trans
    (mul_le_mul_of_nonneg_right hs (by positivity))

theorem product_price (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ha : BoundedCoeff l A) (hy : BoundedCoeff l Y) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ x : X, ∀ M : H →L[ℝ] U →L[ℝ] E,
      ‖Series.product M A Y s n (fun _ => x)‖ ≤ C * ‖M‖ * ‖x‖^n := by
  obtain ⟨a,h₁,h₂⟩ := uniform_coeff ha
  obtain ⟨b,h₃,h₄⟩ := uniform_coeff hy
  refine ⟨∑ i ∈ range (n+1), a i * b (n-i),
    sum_nonneg fun i _ => (mul_pos (h₁ i) (h₃ (n-i))).le,?_⟩
  filter_upwards [(eventually_all_finset (range (n+1))).mpr (fun i _ => h₂ i),
    (eventually_all_finset (range (n+1))).mpr (fun i _ => h₄ (n-i))] with s hp hq x M
  rw [Series.diag,sum_mul,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hx : ‖x‖^n = ‖x‖^i * ‖x‖^(n-i) := by
    rw [← pow_add,Nat.add_sub_of_le (mem_range_succ_iff.mp hi)]
  refine (M.le_opNorm₂ _ _).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (hp i hi x) (norm_nonneg M)) (hq i hi x)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hp i hi x)))).trans_eq ?_)
  rw [hx]
  ring

theorem product_diff (M N : H →L[ℝ] U →L[ℝ] E) (A : Family ℕ X H) (Y : Family ℕ X U)
    (s n : ℕ) (x : X) :
    Series.product M A Y s n (fun _ => x) - Series.product N A Y s n (fun _ => x) =
      Series.product (M-N) A Y s n (fun _ => x) := by
  simp only [Series.diag,← sum_sub_distrib,_root_.sub_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
