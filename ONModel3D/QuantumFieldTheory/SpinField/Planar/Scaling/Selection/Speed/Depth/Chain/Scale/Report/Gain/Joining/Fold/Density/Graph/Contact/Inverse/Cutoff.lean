module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Accurate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test a finite observation on the unit balls of the two real directions. The common time weight must be applied exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Asymptotics Meet Network Resolve Selection.Path Selection.Path.Series
open Exterior (matched reduce roll charged finiteRow)
open scoped Topology

set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 1536

variable {X E D : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {γ η : ℝ}
    {Y J : Family ℕ X (Both (D →L[ℝ] E))}
local notation "Col" => D →L[ℝ] E
local notation "Hist" => Both (D →L[ℝ] E)
local notation "Act" => E →L[ℝ] E
local notation "Op" => Both (D →L[ℝ] E) →L[ℝ] Both (D →L[ℝ] E)

abbrev Observation (X D E : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℕ → ℕ → ℕ → X → ℤ → ℕ → D →L[ℝ] E

def Accurate (l : Filter ℕ) (w : ℕ → ℝ) (γ : ℝ)
    (A : Family ℕ X (Both (D →L[ℝ] E))) (P : Observation X D E) :=
  ∀ n M : ℕ, ∀ᶠ B : ℝ in atTop, ∀ᶠ s in l, ∀ m ≥ n, ∀ x (t : ℤ),
    |(t:ℝ)| ≤ B * window w s →
    ‖branch t (A s n (fun _ => x)) -
      Exterior.weight γ t • P s m n x t ⌈B * window w s⌉₊‖ ≤ w s^M * ‖x‖^n

omit [NormedSpace ℝ X] in
theorem accuracy {η ε : ℝ} (hη : η ∈ Set.Ioo (0:ℝ) 1) (t : ℤ)
    {a b : D →L[ℝ] E} {x : X} {y : D} {z : E} {n k : ℕ} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (he : 0 ≤ ε) (hl : ε ≤ 1/2)
    (ha : ‖a - Exterior.weight η t • b‖ ≤ ε^(n+1)*‖x‖^k)
    (hb : ‖z - b y‖ ≤ ε^(n+1)) :
    ‖Exterior.weight η t • z - a y‖ ≤ ε^n := by
  have hw := Exterior.weight_pos hη.1 t
  have hw' : Exterior.weight η t ≤ 1 := pow_le_one₀ hη.1.le hη.2.le
  have hu := ((a - Exterior.weight η t • b).le_opNorm y).trans
    (mul_le_of_le_one_right (norm_nonneg _) hy)
  have hu' := hu.trans (ha.trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) hx)))
  have hz : ‖Exterior.weight η t • (z-b y)‖ ≤ ε^(n+1) := by
    rw [norm_smul,Real.norm_of_nonneg hw.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans hb
  have h := (norm_sub_le ..).trans (add_le_add hz hu')
  rw [smul_sub,_root_.sub_apply,_root_.smul_apply,sub_sub_sub_cancel_right] at h
  rw [pow_succ,← mul_add] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith only [hl]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
