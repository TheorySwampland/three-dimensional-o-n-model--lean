module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Matrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pay the initial row and all shorter rows before restoring the desired coefficients. The estimate uses the measured interval itself at each shifted sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Finset Filter Network Network.Flow WordJet
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Meet.Graph (Entries)
open Real (exp log)
open scoped Classical Matrix Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {k n T : ℕ} {A B Z R δ ε : ℝ}
    {b : Book κ} {g : Sphere}
    {L : Space Direction →ₗ[Direction] Direction} {G : Sphere → Matrix κ κ Direction}
    {U : Sphere → Space Direction →ₗ[Direction] Direction}


structure Room (κ : Type) [Fintype κ] (T : ℕ) (A : ℝ) : Prop where
  size : (T:ℝ) ≤ exp A
  width : (Fintype.card κ:ℝ) ≤ exp A

variable (h : Room κ T A) (hδ : 0 < δ)
include h

theorem block {X Y : Matrix κ κ Direction}
    (hx : Entries (testNorm k 1) X R) (hy : Entries (testNorm k 1) Y B)
    (hr : 0 ≤ R) (hb : 0 ≤ B) :
    Entries (testNorm k 1) (X*Y) (exp A*(R*B)) := fun i j =>
  ((hx.mul hy) i j).trans (mul_le_mul_of_nonneg_right h.width (mul_nonneg hr hb))

include hδ

theorem start {D : Matrix κ κ Direction}
    (hb : Bounded F b G U g T k δ A A)
    (hd : Entries (testNorm k 1) D (exp Z)) (i : κ) :
    testNorm k 1 ((row F b U g T ᵥ* D) i) ≤ exp (3*A+Z) := by
  have hs (u : κ) : testNorm k 1 (row F b U g T u) ≤ exp A*exp A := by
    simp only [row,total,LinearMap.sum_apply,shift]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.size (Real.exp_pos A).le)
    refine Measured.count (Real.exp_pos _).le (card_range T).le fun n hn => ?_
    exact (hb.1 n (mem_range.mp hn) u).trans
      (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hδ.le (Nat.cast_nonneg n))))
  have he : exp (3*A+Z) = exp A*(exp A*exp A*exp Z) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.width (by positivity))
  refine Measured.count (by positivity) (card_univ (α := κ)).le fun u _ => ?_
  exact (map_mul_le_mul ..).trans
    (mul_le_mul (hs u) (hd u i) (apply_nonneg ..) (by positivity))

theorem short_row (hb : Bounded F b G U g T k δ A A)
    (hn : n ≤ T) (i : κ) :
    testNorm k 1 (current F b G U g n i) ≤ exp (4*A) := by
  have he : exp (4*A) = exp A*(exp A*exp (A+A)) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he]
  refine (current_bound hδ (T := n) (δ := δ) (A := A) (B := A)
    ⟨fun j hj => hb.1 j (hj.trans_le hn),hb.2⟩ i).trans ?_
  exact mul_le_mul ((Nat.cast_le.mpr hn).trans h.size)
    (mul_le_mul_of_nonneg_right h.width (Real.exp_pos _).le) (by positivity) (Real.exp_pos A).le

theorem all_short {ι : Type} {q : ℕ → Sphere} {M : ℕ → Matrix κ ι Direction}
    (hb : ∀ j < T, Bounded F b G U (q j) T k δ A A)
    (hm : ∀ j < T, ∀ i r, testNorm k 1 (M j i r) ≤ exp Z) (i : ι) :
    testNorm k 1 ((∑ j ∈ range T, current F b G U (q j) (T-(j+1)) ᵥ* M j) i) ≤
      exp (6*A+Z) := by
  have he : exp (6*A+Z) = exp A*(exp A*(exp (4*A)*exp Z)) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he,Finset.sum_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.size (by positivity))
  refine Measured.count (by positivity) (card_range T).le fun j hj => ?_
  have ht := mem_range.mp hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.width (by positivity))
  refine Measured.count (by positivity) (card_univ (α := κ)).le fun u _ => ?_
  exact (map_mul_le_mul ..).trans (mul_le_mul (short_row h hδ (hb j ht)
    (Nat.sub_le _ _) u) (hm j ht u i) (apply_nonneg ..) (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
