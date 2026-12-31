module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Scale
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pack center and radius together. A ball in a fixed range of
scales takes one distinct cell of a four-dimensional net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open Shield.Tree (Grid Balls Density eligible shrink)
open March (Zone Prior Spacing)
open Frontier (Layout)
open scoped Classical

variable {T : Type} {R : ℝ} {k : ℕ} {i j : T}

def place (z : Space) (r : ℝ) : Fin 4 → ℝ := Fin.cons r z

theorem near {x y : Space} {r t : ℝ} (h : 0 ≤ R) :
    dist (place x r) (place y t) ≤ R ↔ dist x y ≤ R ∧ |r-t| ≤ R := by
  rw [dist_pi_le_iff h,dist_pi_le_iff h]
  constructor
  · intro he
    exact ⟨fun j => by simpa [place] using he j.succ,
      by simpa [place,Real.dist_eq] using he 0⟩
  rintro ⟨hd,he⟩ j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [place,Real.dist_eq] using he
  simpa [place] using hd i

namespace Mesh

variable (S : Mesh T R k) {r : ℝ}

theorem side_le (i : T) : S.side i ≤ S.unit i := by
  refine le_mul_of_one_le_left (S.positive i).le ?_
  linarith only [S.large]

theorem unique (hi : r < S.side i) (hj : r < S.side j)
    (hd : dist (S.center i) (S.center j) ≤ r) (he : |S.radius i-S.radius j| ≤ r) : i = j := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have hi' := hi.trans_le (S.side_le i)
  have hj' := hj.trans_le (S.side_le j)
  rcases lt_trichotomy (S.side i) (S.side j) with h|h|h
  · linarith only [S.scale_gap h,hj',hl]
  · rcases lt_trichotomy (S.rank i) (S.rank j) with e|e|e
    · linarith only [S.rank_gap h.symm e,hi',hu]
    · by_contra hn
      have hp := S.same i j hn h e
      have hs : S.side i+S.side j ≤ 40*R*(S.side i+S.side j) :=
        le_mul_of_one_le_left (add_nonneg (S.positive i).le (S.positive j).le)
          (by linarith only [S.large])
      linarith only [hp,hi,hd,hs,S.positive j]
    linarith only [S.rank_gap h e,hj',hl]
  linarith only [S.scale_gap h,hi',hu]

def factor (R : ℝ) (k n : ℕ) := 2 * (3*(k:ℝ)*(5000*R)) * 256^(n+1)

def capacity (R : ℝ) (k n : ℕ) := (2*(1+5*factor R k n))^4

variable [Fintype T]

theorem size (hk : 0 < k) (z : Space) (hr : 0 < r) (n : ℕ) :
    ((eligible S.balls z r n).card:ℝ) ≤ capacity R k n := by
  have hR : 0 < R := zero_lt_one.trans_le S.large
  have hp : 0 < factor R k n := by unfold factor; positivity
  let t := r / factor R k n
  have ht : 0 < t := div_pos hr hp
  have small (i : T) (hi : i ∈ eligible S.balls z r n) : 2*t < S.side i := by
    have hl : r/256^(n+1) < S.radius i := (Tree.mem_eligible.mp hi).2.1
    have hs := (div_lt_iff₀ (by positivity : (0:ℝ) < 256^(n+1))).mp
      (hl.trans_le (S.upper i))
    unfold t
    rw [← mul_div_assoc,div_lt_iff₀ hp]
    unfold factor
    unfold unit at hs
    linarith only [hs]
  have hh := packing (eligible S.balls z r n) (fun i => place (S.center i) (S.radius i))
    (z := place z 0) (show 0 ≤ 5*r by positivity) ht
  have hb : 5*r/t = 5*factor R k n := by
    rw [div_eq_iff ht.ne']
    unfold t
    rw [mul_assoc,← mul_div_assoc,mul_comm (factor R k n),mul_div_cancel_right₀ _ hp.ne']
  unfold capacity
  rw [← hb]
  apply hh
  · intro i hi
    obtain ⟨hd,_,hu⟩ := Tree.mem_eligible.mp hi
    refine (near (by positivity)).mpr ⟨hd,?_⟩
    rw [zero_sub,abs_neg,abs_of_pos (show 0 < S.radius i from (S.unit_pos i).trans_le (S.paid i))]
    change S.radius i ≤ _ at hu
    linarith only [hr,hu]
  intro i hi j hj he
  obtain ⟨ha,hb⟩ := (near (by positivity)).mp he
  exact S.unique (small i hi) (small j hj) ha hb

theorem density (hk : 0 < k) (m : ℕ) :
    Density S.balls m (capacity R k 1) (capacity R k (2*m)) :=
  ⟨fun z _ hr => S.size hk z hr _,fun z _ hr => S.size hk z hr _⟩

end Mesh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
