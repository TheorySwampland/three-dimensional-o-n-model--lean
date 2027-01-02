module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Delay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One scalar estimate controls every difference of partial sums. The gauge is added at most once and is absent from the tail beyond shell one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open WordJet

variable {k T m : ℕ} {A ε : ℝ}

def gross (T : ℕ) (A : ℝ) := 2*((T:ℝ)+1)*A

def late (T : ℕ) (ε : ℝ) := ((T:ℝ)+1)*ε

theorem add_price (hA : 0 ≤ A) (T : ℕ) : A ≤ gross T A :=
  le_mul_of_one_le_left hA (by linarith only [Nat.cast_nonneg (α := ℝ) T])

theorem total_price (hA : 0 ≤ A) (hm : m ≤ T) (f : ℕ → Direction)
    (hf : ∀ n ∈ range m, testNorm k 1 (f n) ≤ A) :
    testNorm k 1 (∑ n ∈ range m, f n) ≤ T*A := by
  refine (map_sum_le_sum ..).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hA

variable (u : Column Direction) (a : Color Direction) (g : Sphere) (c d : Fin 2)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (ht : 4 ≤ T)

include hA in
theorem reference_price (ha : testNorm k 1 (a g d c) ≤ A)
    (h : ∀ n < T, testNorm k 1 (average u g c d n) ≤ A)
    (hm : m ≤ T) :
    testNorm k 1 (reference u a g c d m) ≤ ((T:ℝ)+1)*A := by
  have h₀ : testNorm k 1 (if m = 0 then 0 else a g d c) ≤ A := by
    split
    · simpa only [map_zero] using hA
    exact ha
  refine (map_add_le_add ..).trans ((add_le_add h₀ (total_price hA hm
    (average u g c d) fun n hn => h n ((mem_range.mp hn).trans_le hm))).trans_eq ?_)
  rw [add_mul,one_mul,add_comm]

include hA hε ht in
theorem change_bound (ha : testNorm k 1 (a g d c) ≤ A)
    (ha' : testNorm k 1 (a (F.sink 1 g) d c) ≤ A)
    (h : ∀ n < T, testNorm k 1 (average u g c d n) ≤ A)
    (h' : ∀ n < T, testNorm k 1 (average u (F.sink 1 g) c d n) ≤ A)
    (hd : ∀ n < T, T ≤ 2*n →
      testNorm k 1 (average u g c d n - average u (F.sink 1 g) c d (n-1)) ≤ ε) :
    Delayed k T (gross T A) (late T ε) (change F u a g c d) := by
  constructor
  · intro m hm
    refine (map_sub_le_add ..).trans ((add_le_add
      (reference_price u a g c d hA ha h hm)
      (reference_price u a _ c d hA ha' h' ((Nat.sub_le m 1).trans hm))).trans_eq ?_)
    rw [gross,mul_assoc,two_mul]
  intro m hm hn
  obtain ⟨r,rfl⟩ : ∃ r, m = r+1+1 := ⟨m-2,by omega⟩
  have he := increment F u a g c r (T-(r+1+1)) d
  rw [show r+1+1+(T-(r+1+1)) = T by omega] at he
  rw [he]
  refine (total_price hε (Nat.sub_le T _) _ (fun n hn' => ?_)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε)
  have hn₀ := mem_range.mp hn'
  rw [show r+1+n = r+1+1+n-1 by omega]
  exact hd _ (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
