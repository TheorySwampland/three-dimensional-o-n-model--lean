module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Evaluation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiply simultaneous clock and shell readings. Splitting both discounts at their square roots pays for either factor uniformly before convolution. -/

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

variable {K H : Table.Map F.Tone → Table.Map (P × ℕ)}
    {T U : Trace X P}

theorem root {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    Real.sqrt x ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨Real.sqrt_pos.2 hx.1,(Real.sqrt_lt' one_pos).mpr (by simpa only [one_pow] using hx.2)⟩

theorem split (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (a : ℤ) (j : ℕ) :
    fee (Real.sqrt ρ) (Real.sqrt σ) a j * fee (Real.sqrt ρ) (Real.sqrt σ) a j =
      fee ρ σ a j := by
  rw [fee,fee,mul_mul_mul_comm,← mul_pow,← mul_pow,
    Real.mul_self_sqrt hρ.1.le,Real.mul_self_sqrt hσ.1.le]

theorem Record.times (h : Record l w v q K T) (h' : Record l w v q H U)
    (hw : PositiveScale l w) :
    Record l w v q (fun z => Flow.times (K z) (H z))
      (fun s n x a p j => T s n x a p j * U s n x a p j) := by
  intro ρ σ hρ hσ
  obtain ⟨A,B,hA,hB,hm,hr⟩ := h (root hρ) (root hσ)
  obtain ⟨D,E,hD,hE,hn,hs⟩ := h' (root hρ) (root hσ)
  refine ⟨_,_,Series.bounded Flow.times hA hD,writes (bilinear Flow.times hw hB hE) ?_,
    (hm.left _ hD).trans (hn.right _ hB.bounded),?_⟩
  · intro z
    refine Table.ext fun ⟨a,p,j⟩ => ?_
    rw [Flow.times_apply,lift_apply,lift_apply,lift_apply,Flow.times_apply,
      mul_mul_mul_comm,split hρ hσ]
  intro C
  filter_upwards [hr C,hs C] with s h₁ h₂ n i hi x a p j ha hj
  rw [Series.diag,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  refine (map_sum (Table.eval (a,p,j)) _ _).trans ?_
  refine sum_congr rfl fun k hk => ?_
  have hk' := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hi
  refine (congrArg₂ (· * ·) (h₁ n k hk' x a p j ha hj)
    (h₂ n (i-k) ((Nat.sub_le i k).trans hi) x a p j ha hj)).trans ?_
  rw [mul_mul_mul_comm,split hρ hσ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
