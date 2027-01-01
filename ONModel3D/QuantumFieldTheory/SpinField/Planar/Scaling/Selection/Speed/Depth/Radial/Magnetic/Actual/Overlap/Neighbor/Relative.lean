module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Index
import Mathlib.Tactic.Ring

/-! Identify the uncut detector signal and the two rows at the common time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor

open Filter Finset Reference Asymptotics
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Residual (slice slot after Inside Budget)
open Jet (Fields Laws Series Solvers)
open Word.Arm (Sampling)
open Update.Power (Pair)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m N n : ℕ} {K : Channel (width m) A}
    {κ r : ℝ} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {β : Group3 →* Equiv.Perm A} {g l : Filter ℕ} {y : ℕ → ℝ}
    {R S j : ℕ → ℕ} {p q : Time → Letters A} {Z : ℕ → ℕ → Letters A}
    {D : Detector A X} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hz : ∀ s i, Lower (Z s i) κ} {hh : ∀ s i, Homogeneous (Z s i)}
    {u : ∀ n, Sampling X (n+1)} {w : Solvers Z S X}
    {Y : Fields X Z} {F : Laws A X S} {x : ℕ → X}
    {hq : ∀ s, Lower (q s) κ} {hq' : ∀ s, Homogeneous (q s)}


open MeasureTheory



def turn (y : ℕ → ℝ) (x : ℕ → X) (s : ℕ) := y s^8 • x s

def secondRow (F : Laws A X S) (R j : ℕ → ℕ) (x : ℕ → X) (n s : ℕ) :
    Reverse.Row A (S (next j s)) :=
  ∑ d ∈ range n, F (next j s) (x s) d (R (next j s))

def reset (y : ℕ → ℝ) (x : ℕ → X) (s : ℕ) := (y s^8)⁻¹ • x s

theorem turn_small (hy : PositiveScale l y) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) :
    ∀ᶠ s in l, ‖turn y x s‖ ≤ 1 := by
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,hx] with s hp hu h
  rw [turn,norm_smul,Real.norm_of_nonneg (pow_pos hp _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hp.le hu)).trans h

theorem reset_small (hy : PositiveScale l y) (hx : ∀ᶠ s in l, ‖x s‖ ≤ y s^8) :
    ∀ᶠ s in l, ‖reset y x s‖ ≤ 1 := by
  filter_upwards [hy.pos,hx] with s hp h
  rw [reset,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (y s^8)⁻¹),
    inv_mul_le_iff₀ (pow_pos hp _),mul_one]
  exact h

variable (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)

include z

theorem first_exact (j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ) (n s : ℕ) :
    Placement.row F R j y (turn y x) n (after (s,0)) = firstRow F R j x y n s := by
  have h₀ : slot R j (after (s,0)) = R (j s)+1 := by simp [slot,after]
  rw [Placement.row,h₀,firstRow]
  change Polynomial.row (F (j s) (y s^8 • x s)) n (y s^8) (R (j s)+1) = _
  rw [Polynomial.Series.identify z,Polynomial.Series.identify z,smul_smul,
    show y s^8*y s^8 = y s^16 by ring]

theorem second_exact (x : ℕ → X) (hy : PositiveScale l y)
    (hj : Tendsto (next j) l g) (hn : 0 < n) :
    ∀ᶠ s in l, Placement.row F R (next j) y (reset y x) n (s,0) = secondRow F R j x n s ∧
      Reverse.center D hN (hs (next j s)) (secondRow F R j x n s) = x s := by
  filter_upwards [hy.pos,hj.eventually (Polynomial.Series.equations z n)] with s hp he
  have ht : y s^8 • reset y x s = x s := smul_inv_smul₀ (pow_pos hp _).ne' _
  have h₀ : slot R (next j) (s,0) = R (next j s) := by simp [slot]
  have hh : Placement.row F R (next j) y (reset y x) n (s,0) = secondRow F R j x n s := by
    rw [Placement.row,h₀]
    change Polynomial.row (F (next j s) (reset y x s)) n (y s^8) (R (next j s)) = _
    rw [Polynomial.Series.identify z,ht]
    rfl
  refine ⟨hh,?_⟩
  rw [← hh,Placement.row,h₀]
  exact (he (reset y x s) (y s^8)).2.2 hn |>.trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end
