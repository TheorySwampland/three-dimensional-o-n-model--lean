module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Price the exceptional atoms of the receiving output using the same high likelihood moment as in the jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory UniqueCFT.Report Reference NonGaussian
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine)
open Tier (Route)
open Meet.Taylor (table loss logChange)
open Meet.Reading (Hilbert positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {U A : Type} [Fintype U] [Fintype A]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {s N k m a I t j n l : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K} {J : Word A m → Law U}
    {b : U → A} {G : Book (Word A m) U} {μ : Schedule} {r : Route A (Word A m)}
    {p q p' q' : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S x, 0 < entries q' S x}
    {κ y d D c C L e : ℝ}

theorem Precision.output_level {x B : ℝ} (hx : 0 < x) (hB : 0 ≤ B) (hb : B ≤ P.H)
    (he : (4*x)^(t+2) ≤ P.E) :
    (2*(2*(2*(2*x)+charge B (2*x))))^(t+2) ≤ P.err (4*(t+2)) := by
  have h₁ : 4*x ≤ 1 := by
    by_contra! hu
    exact (le_self_pow₀ hu.le (by omega : t+2 ≠ 0)).not_gt
      (lt_of_le_of_lt (he.trans P.small) hu)
  have h₂ : 48 + 144*B^2 ≤ P.H^3 := by
    have ht := pow_le_pow_left₀ hB hb 2
    refine le_trans ?_ (P.increase (by norm_num : (192:ℝ) ≤ 256) 2)
    linarith only [ht,P.pow_one_le 2]
  have h₃ : 4+(48+144*B^2)*(4*x) ≤ P.H^4 := by
    have ht := (mul_le_of_le_one_right (by positivity) h₁).trans h₂
    exact P.plus (i := 1) (by rw [pow_one]; exact le_trans (by norm_num) P.large) ht
  have h₄ : 2*(2*(2*(2*x)+charge B (2*x))) ≤ P.H^4*(4*x) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 4*x))
    unfold charge
    ring
  have hc := charge_nonneg B (2*x)
  refine (pow_le_pow_left₀ (by positivity) h₄ _).trans ?_
  rw [mul_pow,Precision.err,pow_mul]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg (P.pow_pos _).le _)

theorem JetWindow.coarse (h : JetWindow P κ y a t m N)
    (hκ : 0 < κ) (hl : Lower p κ) (hl' : Lower q κ)
    (hk : 0 < k) (hj : 2*k ≤ j) (hdis : distance (2*((t+2)*j)) a p q ≤ y)
    (tr : Track A r J b G) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hp' : ∀ S x, 0 < entries p' S x) (hq' : ∀ S x, 0 < entries q' S x)
    (hs : K.push p = p') (ht : K.push q = q') (hn : n ≤ N) :
    Parcel P (table p' hp' (box n)) (table q' hq' (box n)) k (5*(t+2)) := by
  have hi : combine n m ≤ combine N m := Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _
  have hx := level_pos κ a (combine n m) h.positive
  have hj₀ : 0 < j := by omega
  have hu := block_close hκ hl hl' (by positivity) hdis m n
  have ha : 2*((t+2)*k) ≤ (t+2)*j :=
    (mul_left_comm _ _ _).le.trans (Nat.mul_le_mul_left _ hj)
  have hv := ((hu.lower hx (by positivity) ha).tape J).output (by positivity)
    (by positivity) (tr.image _) (tr.image _)
  rw [block_output hr _ hp' hs,block_output hr _ hq' ht] at hv
  have hx₀ : 0 < 2*(2*(2*logLevel κ a (combine n m) y) +
      charge (loss κ (box (combine n m))) (2*logLevel κ a (combine n m) y)) := by
    unfold charge
    positivity
  refine ⟨t+2,_,hv.right.lower hx₀ (by positivity) (by omega),?_⟩
  have he := Precision.output_level hx hu.nonneg (h.floor _ hi) (h.level _ hi)
  refine (mul_pow (2:ℝ) _ (t+2)).le.trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ zero_le_two (le_trans (by norm_num) P.large) _)
    he (by positivity) (P.pow_pos _).le).trans_eq ?_
  rw [P.err_mul,show t+2 + 4*(t+2) = 5*(t+2) by omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
