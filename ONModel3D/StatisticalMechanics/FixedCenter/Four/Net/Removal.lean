module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel.Result

/-! Removal of all opposite pairs on one edge. This separates its pair
multiplicity from its net current and all the other arrow counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net

open Five.Angular (Flow)
open Arrow (total net)

variable {E : Type} {k : E}

def pairs (k : E) (m : Flow E) := min (m (k,true)) (m (k,false))

abbrev Core (k : E) := {m : Flow E // pairs k m = 0}

def order (m : Core k) : ℕ := (net m.val k).natAbs

theorem counts (m : Core k) :
    (m.val (k,true) = order m ∧ m.val (k,false) = 0) ∨
    (m.val (k,true) = 0 ∧ m.val (k,false) = order m) := by
  have h := m.property
  unfold pairs at h
  unfold order net
  omega

theorem core_total (m : Core k) : total m.val k = order m := by
  rcases counts m with ⟨h,h'⟩ | ⟨h,h'⟩ <;> simp [total, PhaseDiagram.XY.Current.count, h, h']

variable [DecidableEq E]

def extra (k : E) (n : ℕ) : Flow E := fun a => if a.1 = k then n else 0

def fill (m : Core k) (n : ℕ) : Flow E := m.val + extra k n

theorem fill_apply (m : Core k) (n : ℕ) (b : Bool) : fill m n (k,b) = m.val (k,b) + n := by
  simp [fill, extra]

theorem fill_other (m : Core k) (n : ℕ) {i : E} (hi : i ≠ k) (b : Bool) :
    fill m n (i,b) = m.val (i,b) := by
  simp [fill, extra, hi]

theorem total_other (m : Core k) (n : ℕ) {i : E} (hi : i ≠ k) :
    total (fill m n) i = total m.val i := by
  simp only [total, PhaseDiagram.XY.Current.count, fill_other m n hi]

theorem fill_net (m : Core k) (n : ℕ) : net (fill m n) = net m.val := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [net, fill_apply]
  · simp only [net, fill_other m n hi]

theorem fill_order (m : Core k) (n : ℕ) : (net (fill m n) k).natAbs = order m := by
  rw [fill_net]
  rfl

theorem fill_total (m : Core k) (n : ℕ) :
    (total (fill m n) k : ℝ) = (order m : ℝ) + 2 * n := by
  rw [← core_total]
  simp only [total, PhaseDiagram.XY.Current.count, fill_apply, Nat.cast_add]
  ring

theorem fill_pairs (m : Core k) (n : ℕ) : pairs k (fill m n) = n := by
  rw [pairs, fill_apply, fill_apply, min_add_add_right, ← pairs, m.property, zero_add]

def remove (k : E) (m : Flow E) : Core k where
  val := m - extra k (pairs k m)
  property := by
    simp only [pairs, extra, Pi.sub_apply, ite_true]
    omega

theorem fill_remove (k : E) (m : Flow E) : fill (remove k m) (pairs k m) = m := by
  funext a
  refine Nat.sub_add_cancel ?_
  rcases a with ⟨i,b⟩
  by_cases h : i = k
  · subst i
    cases b <;> simp [extra, pairs]
  · simp [extra, h]

theorem remove_fill (m : Core k) (n : ℕ) : remove k (fill m n) = m := by
  refine Subtype.ext ?_
  change fill m n - extra k (pairs k (fill m n)) = m.val
  rw [fill_pairs, fill]
  exact funext fun _ => Nat.add_sub_cancel _ _

def split (k : E) : Core k × ℕ ≃ Flow E where
  toFun p := fill p.1 p.2
  invFun m := (remove k m, pairs k m)
  left_inv p := Prod.ext (remove_fill p.1 p.2) (fill_pairs p.1 p.2)
  right_inv := fill_remove k

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net
end
