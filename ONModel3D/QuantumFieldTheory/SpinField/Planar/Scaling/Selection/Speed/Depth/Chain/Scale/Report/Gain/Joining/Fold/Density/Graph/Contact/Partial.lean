module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The remaining input is measured by the actual transposed front. Its tail is exactly the sum over the missing shells with no further readout of the normalization. -/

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
    (u : Column Direction) (a : Color Direction) (g : Sphere) (c : Fin 2)
    (R : Space Direction →ₗ[Direction] Direction)

theorem column_bound (hA : 0 ≤ A) (hε : 0 ≤ ε) (ht : 4 ≤ T)
    (ha : ∀ d, testNorm k 1 (a g d c * R (u.point g d)) ≤ A)
    (hs : ∀ n < T, testNorm k 1 (R (spoke F u g c n)) ≤ A)
    (he : ∀ n < T, T ≤ 2*n → testNorm k 1 (R (spoke F u g c n)) ≤ ε) :
    Delayed k T (gross T A) (late T ε) (fun m => R (column F u a g c m)) := by
  constructor
  · intro m hm
    rw [expand,map_sub,map_sum,map_sum]
    have h₀ (d : Fin 2) :
        testNorm k 1 (R ((if m = 0 then 0 else a g d c) • u.point g d)) ≤ A := by
      split
      · rw [zero_smul,map_zero,map_zero]
        exact hA
      rw [map_smul,smul_eq_mul]
      exact ha d
    have h₁ := total_price hA hm (fun n => R (spoke F u g c n))
      (fun n hn => hs n ((mem_range.mp hn).trans_le hm))
    refine (map_sub_le_add ..).trans ((add_le_add h₁
      ((map_sum_le_sum ..).trans (sum_le_sum fun d _ => h₀ d))).trans ?_)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,gross]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hA]
  intro m hm hn
  have hx := diff F u a g c m (T-m) (by omega)
  rw [Nat.add_sub_of_le hm] at hx
  rw [← map_sub,hx,map_sum]
  refine (total_price hε (Nat.sub_le T m) _ (fun n hn' => ?_)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε)
  have h := mem_range.mp hn'
  exact he _ (by omega) (by omega)

theorem decayed (hA : 0 ≤ A) (hε : 0 ≤ ε) {x : Direction}
    (h : Decayed k T m A ε x) : Decayed k T m (gross T A) (late T ε) x :=
  ⟨h.1.trans (add_price hA T),fun hm => (h.2 hm).trans
    (le_mul_of_one_le_left hε (le_add_of_nonneg_left (Nat.cast_nonneg _)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
