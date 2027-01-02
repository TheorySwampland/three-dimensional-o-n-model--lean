module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Parallel
import Mathlib.Tactic.Positivity

/-! Take a bounded integer offset before restricting a signed array to either half-line. No copy of the zero period is charged twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Lag
open Lag.Ordinary (Encodes Light)
open Period (Stacked Parallel)
open Resolve (Both branch pair pair_bound)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X E V F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k C : ℕ}
    {D H : ℤ → Family ℕ X E} {p : Family ℕ X E}

variable {f : ℕ → ℤ}
    {A B : Family ℕ X (Flow.Seq E)}

def ratio (k : ℕ) (f : ℕ → ℤ) (i : ℕ) := Fold.discount k i / Fold.discount k (f i).natAbs

theorem ratio_bound (hk : k ≠ 0) (hf : ∀ i, (f i).natAbs ≤ i+C) (i : ℕ) :
    ‖ratio k f i‖ ≤ 2^C := by
  have hh : (f i).natAbs/k ≤ i/k+C := by
    have h := (hf i).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right C (Nat.pos_of_ne_zero hk)) i)
    exact (Nat.div_le_div_right h).trans_eq (Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hk))
  have hd := Fold.discount_pos k i
  have he := Fold.discount_pos k (f i).natAbs
  rw [ratio,Real.norm_of_nonneg (div_pos hd he).le,div_le_iff₀ he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hh) (by positivity))
  rw [pow_add,mul_left_comm,← mul_pow,mul_one_div,div_self two_ne_zero,one_pow,mul_one]
  exact le_rfl

theorem row_bound (hk : k ≠ 0) (hf : ∀ i, (f i).natAbs ≤ i+C) (z : Both E) (i : ℕ) :
    ‖ratio k f i • branch (f i) z‖ ≤ 2^C * ‖z‖ := by
  rw [norm_smul]
  exact mul_le_mul (ratio_bound hk hf _) (Resolve.branch_bound _ _) (norm_nonneg _) (by positivity)

def reindex (hk : k ≠ 0) (hf : ∀ i, (f i).natAbs ≤ i+C) : Both E →L[ℝ] Flow.Seq E :=
  LinearMap.mkContinuous
    ⟨⟨fun z => Flow.Seq.of (fun i => ratio k f i • branch (f i) z) _ (row_bound hk hf z),
      fun z z' => Flow.Seq.ext fun i => by
        change ratio k f i • branch (f i) (z+z') =
          ratio k f i • branch (f i) z + ratio k f i • branch (f i) z'
        rw [map_add,smul_add]⟩,
      fun a z => Flow.Seq.ext fun i => by
        change ratio k f i • branch (f i) (a • z) = a • ratio k f i • branch (f i) z
        rw [map_smul,smul_comm]⟩ (2^C) fun z =>
      Flow.Seq.norm_of (by positivity) (row_bound hk hf z)

theorem encoded (hk : k ≠ 0) (hf : ∀ i, (f i).natAbs ≤ i+C)
    (ha : Encodes k (fun i => D (i:ℤ)) A)
    (hb : Encodes k (fun i => D (-(i:ℤ))) B) :
    Encodes k (fun i => D (f i)) (Move.read (reindex hk hf) (pair A B)) := by
  intro s n x i
  have h (t : ℤ) : branch t (pair A B s n x) =
      Fold.discount k t.natAbs • D t s n x := by
    rw [Resolve.pair_apply]
    cases t with
    | ofNat j => rw [Resolve.branch_nat]; exact ha s n x j
    | negSucc j => rw [Resolve.branch_neg]; exact hb s n x (j+1)
  change ratio k f i • branch (f i) (pair A B s n x) = _
  rw [h,smul_smul,ratio,div_mul_cancel₀ _ (Fold.discount_pos _ _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
