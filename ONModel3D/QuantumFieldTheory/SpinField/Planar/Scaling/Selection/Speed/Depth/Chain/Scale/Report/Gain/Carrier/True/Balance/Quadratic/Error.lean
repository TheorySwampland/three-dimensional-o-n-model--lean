module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Covariance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moment calculus at a common precision. Addition, a bounded
factor, and a finite sum each use explicit powers of the size bound. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Taylor (logChange)
open scoped Classical

variable {P : Precision} {i j k n : ℕ} {X I J : Type} [Fintype X]
    {p q : Law X} {f g h : X → ℝ} {u : X → I} {M B : ℝ}

theorem Moment.relax (h : Moment p k (P.err i) f) (e : i ≤ j) : Moment p k (P.err j) f :=
  h.mono (P.err_mono e)

theorem Moment.join (hf : Moment p k (P.err i) f) (hg : Moment p k (P.err j) g) (hk : 0 < k) :
    Moment p k (P.err (max i j+1)) (fun x => f x + g x) :=
  (hf.add hg hk).mono (P.err_pair zero_le_two (by norm_num) i j)

theorem Moment.diff (hf : Moment p k (P.err i) f) (hg : Moment p k (P.err j) g) (hk : 0 < k) :
    Moment p k (P.err (max i j+1)) (fun x => f x - g x) :=
  (hf.sub hg hk).mono (P.err_pair zero_le_two (by norm_num) i j)

theorem Moment.reverse (hf : Moment p k M (fun x => f x - g x)) :
    Moment p k M (fun x => g x - f x) := hf.dom fun _ => le_of_eq (abs_sub_comm ..)

theorem Moment.chain (hf : Moment p k (P.err i) (fun x => f x - g x))
    (hg : Moment p k (P.err j) (fun x => g x - h x)) (hk : 0 < k) :
    Moment p k (P.err (max i j+1)) (fun x => f x - h x) := by
  simpa only [sub_add_sub_cancel] using hf.join hg hk

theorem Moment.times (hf : Moment p k (P.err i) f) (hg : ∀ x, |g x| ≤ P.H^j) :
    Moment p k (P.err (j+i)) (fun x => g x * f x) :=
  (hf.mul (P.pow_pos j).le hg).mono (P.err_mul ..).le

theorem Moment.against (hf : Moment p k (P.err i) f) (u : X → I) (hk : 0 < k)
    (hg : ∀ x, |g x| ≤ P.H^j) : Moment p k (P.err (j+i+1)) (Balance.cov p u f g) := by
  have ha := hf.cov u hk (P.pow_pos j).le hg
  rw [mul_assoc,P.err_mul] at ha
  exact ha.mono (P.err_increase (by norm_num) _)

theorem Moment.total (s : Finset I) {F : I → X → ℝ} (hk : 0 < k) (hs : (s.card:ℝ) ≤ P.H)
    (h : ∀ j ∈ s, Moment p k (P.err i) (F j)) :
    Moment p k (P.err (i+1)) (fun x => ∑ j ∈ s, F j x) :=
  (Moment.sum s hk (P.err_nonneg _) h).mono
    ((mul_le_mul_of_nonneg_right hs (P.err_nonneg i)).trans_eq (P.err_next i))

theorem Moment.transfer {t : ℕ} (hf : Moment p k (P.err i) f) (hk : 0 < k)
    (hb : ∀ x, |f x| ≤ P.H^j) (hd : Moment q (t*k) M (logChange p q))
    (hM : (2*M)^t ≤ P.err n) :
    Moment q k (P.err (max i (j+n)+1)) f := by
  have h := hf.cross hb (P.pow_pos j).le hd hk
  have he := (mul_le_mul_of_nonneg_left hM (P.pow_pos j).le).trans_eq (P.err_mul j n)
  exact h.mono ((mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
    (by norm_num : (0:ℝ) ≤ 3)).trans (P.err_pair (by norm_num) (by norm_num) _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
