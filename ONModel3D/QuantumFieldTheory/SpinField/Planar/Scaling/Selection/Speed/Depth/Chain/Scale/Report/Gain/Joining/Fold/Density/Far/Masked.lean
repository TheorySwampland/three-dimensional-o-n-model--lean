module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Read
import Mathlib.Tactic.NormNum

/-! Deleting a nonempty family of annuli leaves the same inner problem after adding a remote perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far

open Finset Reference UniqueCFT.Report
open Actual.Update
open Actual.Update.Ring
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Reading.Orbit.Insertion (Degree)
open Real (exp)
open scoped Classical

variable {A U Z : Type} [Fintype A] [Fintype U] {m N n r d s k : ℕ} {P : Precision}
    {b : Word A m × U → Z} {p : Law (Word (Word A m × U) N)}
    {g G : Word (Word A m × U) N → ℝ}

private theorem sum_bound {x y : ℝ} (hx : |x| ≤ P.H^4) (hy : |y| ≤ P.H^4) :
    |x+y| ≤ P.H^6 := by
  refine (abs_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [← two_mul]
  exact (P.increase (by norm_num) _).trans (P.pow_mono (by decide))

set_option maxHeartbeats 1000000 in
theorem annulus (H : Layers A) (hk : 0 < k)
    (hr : 16 ≤ r) (hs : cover d r ≤ s) (hsN : s ≤ N) (hN : Within P (combine N m))
    (hbud : Fibre.Budget P d)
    (hsh : ∀ i : Fin (d+1), ∀ h : box (7*radius r i.val) ⊆ box N,
      Shield p b (2*radius r i.val) h (P.E^(2^d*k)))
    (hg : ReadsOn (fun i : ↥(box N) => i.val ∈ box r) g)
    (hgb : ∀ x, |g x| ≤ P.H^5)
    (hG : ∀ i : Fin (d+1), Exterior b (7*radius r i.val) G)
    (hGb : ∀ x, |G x| ≤ P.H^4)
    (R : Finset (Fin (d+1))) (hR : R.Nonempty) :
    Moment p k (P.err (Fibre.exponent d+1))
      (Fibre.response p (terminal b) d (panel P H r R + G) g -
       Fibre.response p (terminal b) d (panel P H r R) g) := by
  obtain ⟨i,hi⟩ := hR
  let a := radius r i.val
  obtain ⟨har,_,hl,ht⟩ := guard hr (Nat.le_of_lt_succ i.isLt) hs
  have ha : 0 < a := by unfold a; omega
  have hs' : 16*a ≤ N := ht.trans hsN
  have he := hsh i (box_subset (hl.trans hsN))
  have hε := pow_le_pow_of_le_one P.positive.le P.small
    (show k ≤ 2^d*k by exact Nat.le_mul_of_pos_left _ (by positivity))
  have hw : r ≤ combine N m := (show r ≤ N by omega).trans (le_combine _ _)
  have h₁ (x : Word (Word A m × U) N) : |inner P H R r a x| ≤ P.H^6 :=
    (bounded hN hw H R (box_subset (Actual.Update.Ring.inside m ha hs')) x).trans (P.pow_mono (by decide))
  have h₂ (x : Word (Word A m × U) N) : |outer P H R r a x| ≤ P.H^4 :=
    bounded hN hw H R sdiff_subset x
  have h₃ (x) := (hgb x).trans (P.pow_mono (show 5 ≤ 6 by decide))
  have h₄ : ReadsOn (fun i : ↥(box N) => i.val ∈ box (2*a)) g :=
    fun x y e => hg x y fun j hj => e j (box_subset (by unfold a; omega) hj)
  have hout : Exterior b (7*a) (outer P H R r a : Word (Word A m × U) N → ℝ) :=
    outside_read P H R b hi har
  have hx := hbud.outer hk he hε h₁ (inside_read P H R har)
    (fun x => (h₂ x).trans (P.pow_mono (by decide))) hout h₃ h₄
  have hy : Exterior b (7*a) ((outer P H R r a) + G) := by
    intro x y h e
    rw [Pi.add_apply,Pi.add_apply,hout x y h e,hG i x y h e]
  have hz := hbud.outer hk he hε h₁ (inside_read P H R har)
    (fun x => sum_bound (h₂ x) (hGb x)) hy h₃ h₄
  rw [split P H R ha hs',add_assoc]
  exact (hz.chain hx.reverse hk).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
