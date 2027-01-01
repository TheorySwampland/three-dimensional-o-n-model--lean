module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Parity
import Mathlib.Tactic.Ring

/-! Group consecutive arm lengths in pairs. The lower reading at each cut and the ordinary coefficient are evaluated at precisely the same delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open scoped Topology Ring

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℕ} {w : ℕ → ℝ}
    {k : ℕ} {v : Family ℕ X X} {P : Family ℕ X (Flow.Seq E)}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {D : ℕ → Family ℕ X E} {U : ℕ → Family ℕ X (X →L[ℝ] K)}
    {S : Family ℕ X (Flow.Seq (X →L[ℝ] K))}
    {m : ℕ → E →L[ℝ] K →L[ℝ] K} {J : ℕ → ℕ} {r : ℕ}

def along (k : ℕ) (m : ℕ → E →L[ℝ] K →L[ℝ] K)
    (D : ℕ → Family ℕ X E) (U : ℕ → Family ℕ X (X →L[ℝ] K))
    (s n i : ℕ) (x : X) (j : ℕ) : X →L[ℝ] K :=
  (1/2:ℝ)^j • (m j (D (j*k+k) s i (fun _ => x))).comp
    (U (j*k+k) s (n-i) (fun _ => x))

def partialRow (k : ℕ) (m : ℕ → E →L[ℝ] K →L[ℝ] K)
    (D : ℕ → Family ℕ X E) (U : ℕ → Family ℕ X (X →L[ℝ] K))
    (J : ℕ → ℕ) (n : ℕ) (z : ℕ × X) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (J z.1), along k m D U z.1 n i z.2 j

def sectionSum (k : ℕ) (m : ℕ → E →L[ℝ] K →L[ℝ] K)
    (P : Family ℕ X (Flow.Seq E)) (S : Family ℕ X (Flow.Seq (X →L[ℝ] K)))
    (J : ℕ → ℕ) (n : ℕ) (z : ℕ × X) (r : ℕ) :=
  arm_sum (pairedLevel m r) (Move.read (side k r) P) (Move.read (side k r) S) J n z

theorem as_arms (hk : k ≠ 0) (hr : r ≤ 1)
    (hp : Encodes (2*k) D P) (hs : Packed (2*k) U S) (J : ℕ → ℕ) (n : ℕ) (z : ℕ × X) :
    sectionSum k m P S J n z r =
      ∑ i ∈ range (n+1), ∑ j ∈ range (J z.1), along k m D U z.1 n i z.2 (2*j+r) := by
  have hU : Encodes (2*k) U S := hs
  unfold sectionSum arm_sum partial_arm
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact paired_entry m r j _ _ (hp.side hk hr z.1 i (fun _ => z.2) j)
    (hU.side hk hr z.1 (n-i) (fun _ => z.2) j)

theorem split {V : Type*} [AddCommMonoid V] (f : ℕ → V) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) =
      (∑ i ∈ range n, f (2*i+0)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ (fun i => f (2*i+0)),
      sum_range_succ (fun i => f (2*i+1)),Nat.add_zero]
    exact congrArg (· + _) (add_right_comm _ _ _) |>.trans (add_assoc _ _ _)

theorem halves (hk : k ≠ 0) (hp : Encodes (2*k) D P) (hs : Packed (2*k) U S)
    (J : ℕ → ℕ) (n : ℕ) (z : ℕ × X) :
    partialRow k m D U (fun s => 2*J s) n z =
      sectionSum k m P S J n z 0 + sectionSum k m P S J n z 1 := by
  rw [as_arms hk (by decide) hp hs,as_arms hk le_rfl hp hs,← sum_add_distrib]
  exact sum_congr rfl fun i _ => split (along k m D U z.1 n i z.2) _

theorem initial_arm (hk : k ≠ 0) (hs : Packed k U S) (D₀ : Family ℕ X E)
    (J : ℕ → ℕ) (n : ℕ) (z : ℕ × X) :
    partialRow k m (fun _ => D₀) U J n z =
      arm_sum m D₀ (track k S 0) J n z := by
  unfold partialRow arm_sum partial_arm
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs.arm hk,ContinuousLinearMap.comp_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
