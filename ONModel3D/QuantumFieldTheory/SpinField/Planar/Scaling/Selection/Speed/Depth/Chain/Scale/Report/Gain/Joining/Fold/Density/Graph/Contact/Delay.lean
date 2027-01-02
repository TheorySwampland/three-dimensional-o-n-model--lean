module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Near the start of the chain the delayed column has a short missing tail. At the other end the preceding chain is already small. These estimates apply to both kinds of delay. -/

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

variable {k T n m : ℕ} {A ε : ℝ}
    {x : Direction} {v : ℕ → Direction}

structure Delayed (k T : ℕ) (A ε : ℝ) (v : ℕ → Direction) : Prop where
  bound : ∀ m ≤ T, testNorm k 1 (v m) ≤ A
  tail : ∀ m ≤ T, T ≤ 2*m → testNorm k 1 (v T - v m) ≤ ε

def Decayed (k T n : ℕ) (A ε : ℝ) (x : Direction) :=
  testNorm k 1 x ≤ A ∧ (T ≤ 2*(n+1) → testNorm k 1 x ≤ ε)

theorem delay (hx : Decayed k T n A ε x) (hv : Delayed k T A ε v)
    (he : 0 ≤ ε) (hm : m ≤ T) (hl : T ≤ n+1+m) :
    testNorm k 1 (x*v T - x*v m) ≤ 2*A*ε := by
  rw [← mul_sub]
  have hA : 0 ≤ A := (apply_nonneg ..).trans hx.1
  refine (map_mul_le_mul ..).trans ?_
  by_cases h : T ≤ 2*m
  · refine (mul_le_mul hx.1 (hv.tail m hm h) (apply_nonneg ..) hA).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hA]) he
  have hd := (map_sub_le_add (testNorm k 1) (v T) (v m)).trans
    (add_le_add (hv.bound T le_rfl) (hv.bound m hm))
  refine (mul_le_mul (hx.2 (by omega)) hd (apply_nonneg ..) he).trans_eq ?_
  rw [← two_mul,mul_comm]

theorem delays {ι : Type} [Fintype ι] {f : ι → Direction} {z : ι → ℕ → Direction}
    (hf : ∀ i, Decayed k T n A ε (f i)) (hz : ∀ i, Delayed k T A ε (z i))
    (he : 0 ≤ ε) (hm : m ≤ T) (hl : T ≤ n+1+m) :
    testNorm k 1 ((∑ i, f i*z i T) - ∑ i, f i*z i m) ≤
      (Fintype.card ι:ℝ)*(2*A*ε) := by
  rw [← sum_sub_distrib]
  refine (map_sum_le_sum ..).trans ((sum_le_sum (fun i _ => delay (hf i) (hz i) he hm hl)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

variable [Fintype κ] (b : Book κ) (L : Space J →ₗ[J] J)
    (G : Sphere → Matrix κ κ J) (g : Sphere)

def action (i : κ) : Space J →ₗ[J] J :=
  ∑ z, G g i z • rear b L g z

theorem action_read (u : Column J) (a : Color J) (c : Fin 2) (n : ℕ) (i : κ) :
    action b L G g i (column F u a g c n) =
      (G g *ᵥ input F b L u a g c n) i := by
  simp only [action,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
