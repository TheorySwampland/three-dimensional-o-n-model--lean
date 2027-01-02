module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Masked
import Mathlib.Tactic.NormNum

/-! Clip a distant perturbation together with the energy on the same law. The reserve is independent of the number of sites. -/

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

open Chain.Scale.Report.Gain.Carrier.Spin (cut cut_bound)

variable {X : Type} [Fintype X] {q : Law X}

private theorem two_terms {x y : ℝ} (hx : |x| ≤ P.H^4) (hy : |y| ≤ P.H^4) :
    |x+y| ≤ P.H^5 :=
  (abs_add_le _ _).trans ((add_le_add hx hy).trans (by rw [← two_mul]; exact P.increase (by norm_num) _))

theorem trimmed {E V A : X → ℝ} (hk : 0 < k) (ha : ∀ x, |A x| ≤ P.H^4)
    (he : Moment q k (P.err 3) (fun x => E x - A x))
    (hv : Moment q ((P.reserve+1)*k) (P.H^1) V) :
    Fibre.Cut P q k (E+V) (A + fun x => cut (P.H^(1+1)) (V x)) := by
  refine ⟨fun x => two_terms (ha x)
    ((cut_bound (P.pow_pos _).le _).trans (P.pow_mono (by decide))),?_⟩
  simp only [Pi.add_apply]
  have hh := (he.join hv.trim hk).relax (show max 3 1 + 1 ≤ 5 by decide)
  exact hh.dom fun x => le_of_eq (congrArg abs (add_sub_add_comm _ _ _ _))

set_option maxHeartbeats 1300000 in
theorem restore (H : Layers A) (hk : 0 < k)
    (hr : 16 ≤ r) (hs : cover d r ≤ s) (hsN : s ≤ N) (hN : Within P (combine N m))
    (hbud : Fibre.Budget P d)
    (hsh : ∀ i : Fin (d+1), ∀ h : box (7*radius r i.val) ⊆ box N,
      Shield p b (2*radius r i.val) h (P.E^(2^d*k)))
    (hg : ReadsOn (fun i : ↥(box N) => i.val ∈ box r) g)
    {f E : Word (Word A m × U) N → ℝ}
    (hf : Fibre.Cut P p (Fibre.order d k) f g)
    (he : Moment p (Fibre.order d k) (P.err 3) (fun x => E x -
      panel P H r (∅ : Finset (Fin (d+1))) x))
    (hG : ∀ i : Fin (d+1), Exterior b (7*radius r i.val) G)
    (hGb : Moment p ((P.reserve+1)*Fibre.order d k) (P.H^1) G) :
    Moment p k (P.err (Fibre.exponent d+5))
      (fun x => Fibre.response p (terminal b) d (E+G) f x -
        Fibre.response p (terminal b) d E f x) := by
  let V := fun x => cut (P.H^(1+1)) (G x)
  let L (R : Finset (Fin (d+1))) := (panel P H r R : Word (Word A m × U) N → ℝ)
  have h₁ (x) : |V x| ≤ P.H^4 := (cut_bound (P.pow_pos _).le _).trans (P.pow_mono (by decide))
  have h₂ (i : Fin (d+1)) : Exterior b (7*radius r i.val) V :=
    fun x y h e => congrArg (cut _) (hG i x y h e)
  have hd : Degree 1 L := degree P H r m N d U
  have hm := Fibre.compare (p := p) (S := univ) (n := d) (terminal b) (terminal b) g g
    (hd.add (Degree.const 1 V)) hd (by simp) hk (P.err_nonneg _)
    (fun R _ hR => annulus H hk hr hs hsN hN hbud hsh hg hf.uniform h₂ h₁ R hR)
  have hz : Moment p k (P.err (Fibre.exponent d+2))
      (fun x => Fibre.response p (terminal b) d (L ∅ + V) g x -
        Fibre.response p (terminal b) d (L ∅) g x) := by
    refine hm.mono ?_
    rw [card_univ,Fintype.card_fin,← P.err_next (Fibre.exponent d+1)]
    exact mul_le_mul_of_nonneg_right hbud.recovery (P.err_nonneg _)
  have hl : r ≤ combine N m := (radius_le r d).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans ((hs.trans hsN).trans (le_combine ..)))
  have hu (x) : |L ∅ x| ≤ P.H^4 := bounded hN hl H _ (Subset.refl _) x
  have h₃ := hbud.cut hk (terminal b) (trimmed (Fibre.order_pos _ hk) hu he hGb) hf
  have h₄ := hbud.cut hk (terminal b) (show Fibre.Cut P p (Fibre.order d k) E (L ∅)
    from ⟨fun x => (hu x).trans (P.pow_mono (by decide)),he.relax (by decide)⟩) hf
  exact ((h₃.chain hz hk).chain h₄.reverse hk).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
