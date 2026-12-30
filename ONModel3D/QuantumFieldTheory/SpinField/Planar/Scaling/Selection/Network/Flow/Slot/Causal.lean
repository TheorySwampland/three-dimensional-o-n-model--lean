module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Line

/-! A difference kills a prescribed geometric component. On a sequence supported in the strictly positive integers, differencing commutes with every causal convolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

section

variable {R E G : Type} [Ring R] [AddCommGroup E] [Module R E]
    [AddCommGroup G] [Module R G]

/-- A discrete difference with multiplier `a`. -/
def difference (a : R) (x : ℤ → E) (n : ℤ) := x (n+1) - a • x n

theorem difference_sub (a : R) (x y : ℤ → E) (n : ℤ) :
    difference a (x-y) n = difference a x n - difference a y n := by
  rw [difference,difference,difference,Pi.sub_apply,Pi.sub_apply,smul_sub]
  abel

theorem difference_add (a : R) (x y : ℤ → E) (n : ℤ) :
    difference a (x+y) n = difference a x n + difference a y n := by
  rw [difference,difference,difference,Pi.add_apply,Pi.add_apply,smul_add]
  abel

theorem difference_map (a : R) (L : E →ₗ[R] G) (x : ℤ → E) (n : ℤ) :
    difference a (L ∘ x) n = L (difference a x n) := by
  rw [difference,difference,Function.comp_apply,Function.comp_apply,map_sub,map_smul]

/-- The coefficient of a convolution whose kernel starts at index one. -/
def history (A : ℕ → E →ₗ[R] G) (x : ℤ → E) (n : ℤ) :=
  ∑ j ∈ Finset.range n.toNat, A j (x (n - ((j:ℤ)+1)))

theorem history_nonpos (A : ℕ → E →ₗ[R] G) (x : ℤ → E) {n : ℤ} (hn : n ≤ 0) :
    history A x n = 0 := by simp [history,Int.toNat_eq_zero.mpr hn]

theorem difference_history (a : R) (A : ℕ → E →ₗ[R] G) {x : ℤ → E} (h : x 0 = 0) (n : ℤ) :
    difference a (history A x) n = history A (difference a x) n := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [difference,history_nonpos A x (show n+1 ≤ 0 by omega),history_nonpos A x hn.le,
      history_nonpos _ _ hn.le,smul_zero,sub_zero]
  rw [difference,history,history,history,show (n+1).toNat = n.toNat + 1 by omega,
    Finset.sum_range_succ,Int.toNat_of_nonneg hn,sub_self,h,map_zero,add_zero,
    Finset.smul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [difference,map_sub,map_smul,show n+1-((j:ℤ)+1) = n-((j:ℤ)+1)+1 by omega]

theorem difference_causal (a : R) {x : ℤ → E} (h : ∀ n ≤ 0, x n = 0) :
    ∀ n < 0, difference a x n = 0 := by
  intro n hn
  rw [difference,h _ (by omega),h _ hn.le,smul_zero,sub_zero]

end

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A shift-invariant operator with known action on causal inputs. -/
structure Causal (T : Line E →L[ℝ] Line G) (A : ℕ → E →L[ℝ] G) : Prop where
  shift : ∀ x, T (Line.move (-1) 1 x) = Line.move (-1) 1 (T x)
  finite : ∀ x : Line E, (∀ n < 0, x n = 0) → ∀ n,
    T x n = history (fun j => (A j).toLinearMap) x n

namespace Causal

variable {T : Line E →L[ℝ] Line G} {A : ℕ → E →L[ℝ] G}

theorem of_sum (h : HasSum (fun j : ℕ => Line.move ((j:ℤ)+1) (A j)) T) : Causal T A := by
  have hs (x : Line E) (n : ℤ) : HasSum (fun j : ℕ => A j (x (n-((j:ℤ)+1)))) (T x n) :=
    (BoundedContinuousFunction.evalCLM ℝ n).hasSum
      ((ContinuousLinearMap.apply ℝ (Line G) x).hasSum h)
  constructor
  · intro x
    apply BoundedContinuousFunction.ext
    intro n
    change T (Line.move (-1) 1 x) n = T x (n- -1)
    exact (hs _ _).unique ((hs x _).congr_fun fun j => by
      rw [Line.move_apply,show n-((j:ℤ)+1)- -1 = n- -1-((j:ℤ)+1) by omega]
      rfl)
  intro x hx n
  refine (hs x n).tsum_eq.symm.trans (tsum_eq_sum (s := Finset.range n.toNat) ?_)
  intro j hj
  rw [Finset.mem_range] at hj
  rw [hx _ (by omega),map_zero]

end Causal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
