module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Integral.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Tail
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Convergence takes place in the norm of the whole signed array. A single symmetric truncation works for every exterior reference and every measured point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Tuning Hulled)
open Resolve (Both branch)
open Real (exp log)
open Time (Margin)
open Term (Address budget)
open scoped Topology Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5100
variable {κ : Type} {F : Frame κ} {δ γ : ℝ}

variable {ι X : Type} [Fintype ι] [MeasurableSpace ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : Rate F δ γ)

local notation "Inputs" => Both (X →L[ℝ] (ι → ℝ))
local notation "Outputs" => Both (X →L[ℝ] Table.Map Hulled)
local notation "W" => Table.Map (Address ι)
variable {l : Filter ℕ} {w : ℕ → ℝ}
    (A : Family ℕ X (Table.Map (Address ι)))
    (S : Family ℕ X (Both (X →L[ℝ] (ι → ℝ))))

def result : Family ℕ X (Outputs) :=
  Series.apply (Move.read (kernel c X ι) A) S

def piece (s n : ℕ) (x : X) (j : ℤ) : Outputs :=
  ∑ i ∈ range (n+1), wave c X ι j (A s i (fun _ => x)) (S s (n-i) (fun _ => x))

theorem piece_sum (s n : ℕ) (x : X) :
    HasSum (piece c A S s n x) (result c A S s n (fun _ => x)) := by
  rw [result,Series.apply,Series.diag]
  exact hasSum_sum (s := range (n+1)) fun i _ =>
    kernel_sum c (A s i (fun _ => x)) (S s (n-i) (fun _ => x))

variable {A S}

private theorem estimates {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : Family ℕ X Y} (hp : BoundedCoeff l P) (n : ℕ) :
    ∃ C : ℕ → ℝ, (∀ i, 0 < C i) ∧
      ∀ᶠ s in l, ∀ i ∈ range (n+1), ∀ x : X,
        ‖P s i (fun _ => x)‖ ≤ C i * ‖x‖^i := by
  choose C hC h using fun i => (hp i).exists_pos
  refine ⟨C,hC,(eventually_all_finset _).mpr fun i _ => ?_⟩
  filter_upwards [(h i).bound] with s hs x
  rw [norm_one,mul_one] at hs
  exact (Meet.term_bound P i (fun _ => x) s).trans (mul_le_mul_of_nonneg_right hs (by positivity))

theorem piece_bound (hA : BoundedCoeff l A) (hS : BoundedCoeff l S) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ x j, ‖piece c A S s n x j‖ ≤
      C * (Time.discount F (δ/2)/c.ρ)^j.natAbs * ‖x‖^n := by
  obtain ⟨u,hu,h₁⟩ := estimates hA n
  obtain ⟨v,hv,h₂⟩ := estimates hS n
  have h₀ := amount_nonneg F δ ι
  refine ⟨∑ i ∈ range (n+1), amount F δ ι * u i * v (n-i),sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg h₀ (hu i).le) (hv _).le),?_⟩
  filter_upwards [h₁,h₂] with s ha hb x j
  rw [piece,sum_mul,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hv' := hb (n-i) (mem_range_succ_iff.mpr (Nat.sub_le _ _)) x
  have hx : ‖x‖^n = ‖x‖^i * ‖x‖^(n-i) := by
    rw [← pow_add,Nat.add_sub_of_le (mem_range_succ_iff.mp hi)]
  refine (wave_price c j _ _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha i hi x) (bill_pos c ι j)) hv'
    (norm_nonneg _) (mul_nonneg (bill_pos c ι j) (mul_nonneg (hu i).le (by positivity)))).trans_eq ?_
  rw [hx,bill]
  ring

theorem tail (hw : PositiveScale l w) (hA : BoundedCoeff l A) (hS : BoundedCoeff l S)
    (n M : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 →
      ‖result c A S s n (fun _ => x) -
        ∑ j ∈ Icc (-(depth w b s:ℤ)) (depth w b s:ℤ), piece c A S s n x j‖ ≤ w s^M := by
  filter_upwards [Resolve.truncate hw c.decay n (fun s x => piece_sum c A S s n x)
    (piece_bound c hA hS n) M] with b hb
  filter_upwards [hw.pos,hb] with s hs h x hx
  exact (h x).trans (mul_le_of_le_one_right (pow_pos hs M).le (pow_le_one₀ (norm_nonneg _) hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral
end
