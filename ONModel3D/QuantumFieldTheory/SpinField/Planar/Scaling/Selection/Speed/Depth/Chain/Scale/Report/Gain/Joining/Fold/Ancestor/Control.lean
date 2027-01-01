module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Budget four times the moment at one lower degree. At degree zero the prediction remains a contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {k r : ℕ} {A B : ℝ} {f g : Ω → Direction}

variable {W : Ω → Direction} {M E : ℝ} {d : ℕ}

def order (k r d : ℕ) := 4^(k-d)*r

theorem order_pos (k d : ℕ) (hr : 0 < r) : 0 < order k r d := by
  unfold order
  positivity

theorem order_step (hd : d < k) (r : ℕ) :
    order k r d = 2*(2*order k r (d+1)) := by
  unfold order
  rw [show k-d = k-(d+1)+1 by omega,pow_succ]
  ring

structure Controlled (p : Law Ω) (b : Ω → Y) (W : Ω → Direction) (k r : ℕ) (M : ℝ) : Prop where
  unit : ∀ x, constantCoeff (W x) = 1
  centered : ∀ d < k, BoundedJet p (d+1) (order k r d) M (fun x => W x-1)
  inverse : ∀ d < k, BoundedJet p (d+1) (2*order k r (d+1)) M
    (fun x => (project univ p.mass b W x)⁻¹)

theorem ordinary_only (p : Law Ω) (b : Ω → Y) (hW : ∀ x, constantCoeff (W x) = 1)
    (r : ℕ) (f : Ω → Direction) :
    BoundedJet p 0 r 0 (remainder p b W f) := by
  apply Moment.uniform _ _ le_rfl
  intro x
  simp only [testNorm,radius_eq,Nat.zero_add,sum_range_one,realNorm_eq,
    coeff_zero_eq_constantCoeff_apply,remainder_constant p b hW,abs_zero,zero_mul,le_refl]

variable {c : Ω → Y}

theorem Controlled.apply (h : Controlled p c W k r M) (hr : 0 < r) (hd : d ≤ k)
    (hB : 0 ≤ B) (hf : BoundedJet p d (order k r d) A f)
    (hl : ∀ j < d, BoundedJet p j (order k r j) B f) :
    BoundedJet p d (order k r d) (A + (2*M*M)*B) (conditional p.mass c W f) := by
  cases d with
  | zero =>
    rw [innovation_eq p c h.unit]
    refine ((hf.project_bound c).plus (ordinary_only p c h.unit _ f)
      (order_pos _ _ hr)).mono (add_le_add le_rfl ?_)
    exact mul_nonneg (by nlinarith [sq_nonneg M]) hB
  | succ d =>
    have ha := h.centered d hd
    have hb := hl d (Nat.lt_succ_self d)
    rw [order_step hd] at ha hb
    exact conditional_bound c (order_pos _ _ hr) h.unit ha (h.inverse d hd) hb hf

variable {D Z L : Type} {a : Ω → D} {e : Ω → Z} {b : Ω → L} {V J : Ω → Direction}

theorem Controlled.advance (h : Controlled p c W k r M) (hr : 0 < r) (hd : d ≤ k)
    (hb : ∀ x y, a x = a y → b x = b y) (hc : ∀ x y, e x = e y → c x = c y)
    (ht : Avoids p.mass a b c)
    (hw : ∀ x y, a x = a y → W x = W y) (hf : ∀ x y, a x = a y → f x = f y)
    (hV : ∀ x, constantCoeff (V x) = 1) (hj : ∀ x y, c x = c y → J x = J y)
    (hB : 0 ≤ B)
    (ha : BoundedJet p d (order k r d) A (conditional p.mass b W f))
    (hl : ∀ j < d, BoundedJet p j (order k r j) B (conditional p.mass b W f))
    (he : BoundedJet p d (order k r d) E (error p.mass e c W V J f)) :
    BoundedJet p d (order k r d) (A+E+2*M*M*B)
      (conditional p.mass c V (conditional p.mass e W f)) := by
  rw [funext (retain p.positive hb hc ht hw hf h.unit hV hj)]
  exact ((h.apply hr hd hB ha hl).plus he (order_pos _ _ hr)).mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
