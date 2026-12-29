module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Column
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev

/-! Rectangular pieces of a doubled spatial aperture, before the
boundary legs are attached. The coordinates are physical positions
on the first sheet, with complete time columns at each position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Double Finset

abbrev Line (n m : ℕ) (w : ℕ+) := Fin w.val → Column n m

abbrev Rect (n m : ℕ) (w h : ℕ+) := Fin w.val → Line n m h

abbrev Label (n m : ℕ) (w : ℕ+) := Fin w.val → Double.Pattern n m

def endpoint (w : ℕ+) (s : Bool) : Fin w.val := if s then Fin.rev 0 else 0

variable {n m : ℕ} {w h : ℕ+}

def inside (u : Line n m w) : ℝ :=
  ∏ i : Fin (w.val-1), across (u ⟨i.val,by omega⟩) (u ⟨i.val+1,by omega⟩)

def join (u v : Line n m w) : ℝ := ∏ i, across (u i) (v i)

def cover (p : Label n m w) (u : Line n m w) : ℝ := ∏ i, port (p i) (u i)

def idle (u : Line n m w) : ℝ := cover (fun _ _ => none) u

def horizontal (u : Rect n m w h) (s : Bool) : Line n m w :=
  fun i => u i (endpoint h s)

def vertical (u : Rect n m w h) (s : Bool) : Line n m h := u (endpoint w s)

def body [NeZero m] (u : Rect n m w h) : ℝ :=
  (∏ i, ∏ j, siteWeight (u i j)) * (∏ j, inside (fun i => u i j)) * (∏ i, inside (u i))

theorem join_comm (u v : Line n m w) : join u v = join v u :=
  Finset.prod_congr rfl fun _ _ => across_comm _ _

@[simp] theorem rev_endpoint (w : ℕ+) (s : Bool) :
    (endpoint w s).rev = endpoint w (!s) := by
  cases s <;> simp [endpoint]

theorem inside_reverse (u : Line n m w) :
    inside (fun i => u i.rev) = inside u := by
  unfold inside
  rw [← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin (w.val-1)))
    (fun i => across (u ⟨i.val,by omega⟩) (u ⟨i.val+1,by omega⟩))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [across_comm]
  apply congrArg₂ across <;> apply congrArg u <;> apply Fin.ext <;>
    simp only [Fin.revPerm_apply,Fin.val_rev] <;> omega

theorem line_product (u : Line n m w) (f g : Fin w.val → ℝ)
    (hf : ∀ i : Fin w.val, ∀ (hi : i.val+1 < w.val), f i = across (u i) (u ⟨i.val+1,hi⟩))
    (hg : ∀ i : Fin w.val, i.val ≠ 0 → g i = 1) :
    (∏ i, f i * g i) = inside u * f (endpoint w true) * g (endpoint w false) := by
  rw [Finset.prod_mul_distrib]
  have h0 : (∏ i, g i) = g (endpoint w false) :=
    Finset.prod_eq_single_of_mem _ (Finset.mem_univ _) fun i _ hi =>
      hg i (fun he => hi (Fin.ext he))
  rw [h0]
  refine congrArg (· * _) ?_
  obtain ⟨k,hk⟩ := w
  cases k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ k =>
    refine (Fin.prod_univ_castSucc (n := k) f).trans ?_
    have hl : endpoint ⟨k+1,hk⟩ true = Fin.last k := by
      exact Fin.ext rfl
    rw [hl]
    refine congrArg (· * f (Fin.last k)) ?_
    exact Finset.prod_congr rfl fun i _ => hf i.castSucc (Nat.succ_lt_succ i.isLt)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
