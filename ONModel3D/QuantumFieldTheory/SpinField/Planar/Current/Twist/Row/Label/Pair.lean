module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Volume

/-! Three four-point words determine the surviving dipole.
Consequently the field vertex with radius zero can be removed from
the entire loss, without any comparison between the path laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open NonGaussian.Bridge
open NonGaussian.Bridge.Chain (see)
open Scaling.Thermal.Length.Arrival (four)
open Scaling.Thermal.Length.Weak (ghost)
open Jump (loss)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ}

theorem pairing (hq : 0 ≤ q) (y v i j : I) :
    see G q y v (fun r => response G r i j) =
      (four G y i v j q + four G y j v i q - four G y v i j q) / 2 := by
  have h (a b x w : I) : four G a b x w q =
      see G q a x (fun r => response G r b w) + see G q a w (fun r => response G r b x) :=
    Chain.Adaptive.pair_follow G hq b a x w
  have hc (a b x w : I) : see G q a b (fun r => response G r x w) =
      see G q a b (fun r => response G r w x) :=
    congrArg (see G q a b) (funext fun _ => response_comm ..)
  rw [h,h,h,hc y v j i, hc y i v j, hc y j v i]
  ring

theorem loss_formula (hq : 0 ≤ q) (D : Finset α) (P : α → I) (y v : I) :
    loss G q D P y v =
      ∑ i ∈ D, ∑ j ∈ D, (response G q y v * response G q (P i) (P j) -
        (four G y (P i) v (P j) q + four G y (P j) v (P i) q -
          four G y v (P i) (P j) q) / 2) := by
  let F i j := fun r => response G q (P i) (P j) - response G r (P i) (P j)
  have hf (i j : α) : Continuous (F i j) := continuous_const.sub (continuous_response ..)

  refine (Chain.see_sum G hq y v D (f := fun i r => ∑ j ∈ D, F i j r)
    (fun i => continuous_finsetSum _ fun j _ => hf i j)).trans ?_
  refine Finset.sum_congr rfl fun i _ => (Chain.see_sum G hq y v D (hf i)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold F
  rw [Chain.see_sub G hq _ _ continuous_const (continuous_response ..), Chain.see_const G hq,
    pairing G hq]

variable (S : Finset I) {h : ℝ} (hh : 0 ≤ h) {r : Option I → ℝ}

theorem erase_loss (hr : 0 ≤ r) (he : r none = 0) (D : Finset α) (P : α → I) (y v : I) :
    loss (ghost G S hh) r D (some ∘ P) (some y) (some v) =
      loss G (r ∘ some) D P y v := by
  rw [loss_formula _ hr, loss_formula G (show 0 ≤ r ∘ some from fun _ => hr _)]
  simp only [Function.comp_apply, Jump.erase_response G S hh he, erase_four G S hh he]

theorem extend (hr : 0 ≤ r) (he : r none = 0) {D : Finset Site} {P : Site → I}
    {y : I} {β ξ H : ℝ} {z : Site} {s L t : ℕ}
    (hl : Jump.TwoLabel G (r ∘ some) P y D β ξ H z s L t) :
    Jump.TwoLabel (ghost G S hh) r (some ∘ P) (some y) D β ξ H z s L t := by
  intro v hv hd hp
  simp only [Jump.total, Function.comp_apply, Jump.erase_response G S hh he] at hp
  rw [Function.comp_apply, erase_loss G S hh hr he]
  simpa only [Function.comp_apply, erase_four G S hh he] using hl v hv hd hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
