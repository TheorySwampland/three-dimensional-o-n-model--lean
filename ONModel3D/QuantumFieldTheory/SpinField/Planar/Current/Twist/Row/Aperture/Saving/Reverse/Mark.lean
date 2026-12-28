module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Price

/-! Put a time mark on either arm, or on both. Cutting the stay
and reversing the two tails is the two-leg identity for the bare
bridge. Each marked arm contributes its two positive endpoints
and a negative double mark to a single common table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Bridge.Chain.Signed (seen measurable_seen)
open scoped ENNReal


variable {I E : Type} [DecidableEq I]

def charge (x : Option I) (b : Kernel I) : Kernel I :=
  match x with
  | none => b
  | some i => Marks.atSite i b

def tick (x : Option I) (q r : I → ℝ) : ℝ≥0∞ :=
  match x with
  | none => 1
  | some i => ENNReal.ofReal (q i - r i)

omit [DecidableEq I] in
theorem measurable_tick (x : Option I) (q : I → ℝ) : Measurable (tick x q) := by
  cases x with
  | none => exact measurable_const
  | some i => exact (measurable_const.sub (measurable_pi_apply i)).ennreal_ofReal

def positive (x y : I) : Option I → (I → ℕ)
  | none => single x
  | some _ => single x + single y

def negative (y : I) : Option I → (I → ℕ)
  | none => single y
  | some a => pair (a,a)

variable [Fintype I]

theorem charge_act (x : Option I) (b : Kernel I) {F : Reading I}
    (hF : Measurable F) (q : I → ℝ) :
    act (charge x b) F q = act b (fun r => tick x q r * F r) q := by
  cases x with
  | none => simp only [charge,tick,one_mul]
  | some i => exact congrFun (Marks.atSite_eq i b hF) q

variable [Fintype E] (g : Bridge.Graph I E) {q : I → ℝ}

def finishPair (z u : I × I) (k : Option I × Option I) (F : Reading I) : Reading I :=
  act (charge k.1 (bare g z.1 u.1)) (act (charge k.2 (bare g z.2 u.2)) F)

theorem close_leg (hq : 0 ≤ q) (x y : I) (k : Option I) (p n : I → ℕ) :
    act (charge k (bare g x y)) (seen g p n) q ≤
      seen g (p + positive x y k) (n + negative y k) q := by
  cases k with
  | none => exact take_one g hq x y p n
  | some a =>
    have hm := measurable_seen g p n
    rw [charge,Marks.atSite_eq _ _ hm,← Signed.two_legs g x y a hm,
      Chain.Site.bare_flip g a x (measurable_act _ hm),Chain.Site.bare_flip g a y hm]
    refine (Marks.below _ hq (H := seen g (p + single y) (n + single a))
      fun r hr _ => take_one g hr y a p n).trans ?_
    rw [positive,negative,show pair (a,a) = single a + single a from rfl,
      add_comm (single x),← add_assoc,← add_assoc]
    exact take_one g hq x a _ _

theorem close_both (hq : 0 ≤ q) (z u : I × I) (k : Option I × Option I) (p n : I → ℕ) :
    finishPair g z u k (seen g p n) q ≤
      seen g (p + positive z.2 u.2 k.2 + positive z.1 u.1 k.1)
        (n + negative u.2 k.2 + negative u.1 k.1) q := by
  refine le_trans ?_ (close_leg g hq z.1 u.1 k.1 _ _)
  exact Marks.below _ hq fun r hr _ => close_leg g hr z.2 u.2 k.2 p n

theorem close_single (hq : 0 ≤ q) (z w : I × I) (u v x : I) (s : Bool) :
    finishPair g z (turn (u,w.1) s) (turn (none,some x) s)
      (seen g (single w.2) (single v)) q ≤
      seen g (pair z + pair w) (pair (x,x) + pair (u,v)) q := by
  have h := close_both g hq z (turn (u,w.1) s) (turn (none,some x) s) (single w.2) (single v)
  cases s <;> simpa only [turn,get,Bool.not_true,Bool.not_false,ite_true,ite_false,
    Bool.false_eq_true,positive,negative,pair,single,add_assoc,add_left_comm,add_comm] using h

theorem close_double (hq : 0 ≤ q) (z w a : I × I) :
    finishPair g z w (some a.1,some a.2) (Z g) q ≤
      seen g (pair z + pair w) (pair (a.1,a.1) + pair (a.2,a.2)) q := by
  have h := close_both g hq z w (some a.1,some a.2) 0 0
  simp only [Signed.seen_zero,zero_add] at h
  simpa only [positive,negative,pair,single,
    add_assoc,add_left_comm,add_comm] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse
end
