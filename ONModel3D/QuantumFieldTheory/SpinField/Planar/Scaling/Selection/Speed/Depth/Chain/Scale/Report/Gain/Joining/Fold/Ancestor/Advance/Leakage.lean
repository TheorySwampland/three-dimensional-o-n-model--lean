module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the physical exterior estimate on a common time segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table)
open Marginal
open Update (Layers)
open Real (exp)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {m M k r : ℕ} {H : ℕ → Layers A} {C B c : ℝ}

def Leakage (hp : ∀ S x, 0 < entries p S x) (H : ℕ → Layers A)
    (k r m M : ℕ) (C c : ℝ) : Prop :=
  ∀ {n : ℕ} {U : Finset Site}, U ⊆ box (n/4) → 32 ≤ n → ∀ hn : n ≤ combine M m,
    ∀ {B : ℝ}, 0 < B → ∀ {f : Word A n → Direction},
      BoundedJet (table p hp (box n)) k (Exterior.input k r) B f → Exterior.Local k f →
      let P := table p hp (box (combine M m))
      let Q := table p hp (box n)
      BoundedJet P k r (C*B*exp (-(c*n)))
        (fun x => conditional P.mass (Exterior.read U) (Marginal.weight H (combine M m))
            (f ∘ extract hn) x -
          conditional Q.mass (Exterior.read U) (Marginal.weight H n) f (extract hn x))

variable {γ : ℝ}
open Meet.Green (discount discount_pos discount_one)
open Marginal.Series (scale scale_pos amplitude)

theorem combine_size (M m : ℕ) :
    1+(combine M m:ℝ) ≤ (1+m+width m:ℝ)*(1+M) := by
  simp only [combine,Nat.cast_add,Nat.cast_mul]
  nlinarith [show (0:ℝ) ≤ (m:ℝ)*M by positivity]

def local_price (K D γ : ℝ) (m a : ℕ) :=
  1 + K*D^a*(1+m+width m:ℝ)^a*exp γ

theorem leak_scale {K D : ℝ} (hK : 1 ≤ K) (hD : 1 ≤ D) (hγ : 0 < γ)
    (M m a R : ℕ) {z i t : ℕ} (hz : z ≤ 1) (hi : i ≤ t) :
    K*(1+(combine M m:ℝ))^a*
      (D*discount (scale γ a) (((R+z+i:ℕ):ℤ)-R))^a ≤
        local_price K D γ m a*(1+(M:ℝ))^a*exp (γ*t) := by
  have hK' := zero_lt_one.trans_le hK
  have hD' := zero_lt_one.trans_le hD
  refine (amplitude hD hK' hγ _ _ _).trans ?_
  have hs : discount γ (((R+z+i:ℕ):ℤ)-R) ≤ exp γ * exp (γ*t) := by
    rw [discount,← Real.exp_add,Real.exp_le_exp,
      show ((↑(R+z+i:ℕ):ℤ)-R) = ↑(z+i:ℕ) by omega,Int.natAbs_natCast]
    have h : ((z+i:ℕ):ℝ) ≤ 1+t := by exact_mod_cast Nat.add_le_add hz hi
    nlinarith
  have hl := pow_le_pow_left₀ (by positivity) (combine_size M m) a
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ K*D^a))
    hs (discount_pos _ _).le (by positivity)).trans ?_
  unfold local_price
  rw [mul_pow]
  have h : 0 ≤ (1+(M:ℝ))^a*exp (γ*t) := by positivity
  rw [add_mul,add_mul,one_mul]
  apply le_add_of_nonneg_of_le h
  exact le_of_eq (by ring)


end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
