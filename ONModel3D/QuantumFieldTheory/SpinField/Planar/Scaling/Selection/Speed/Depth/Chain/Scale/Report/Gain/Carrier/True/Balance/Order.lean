module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Image
import Mathlib.Tactic.Positivity

/-! Restrict log moment estimates to any lower order or pass them
through a sufficient finite record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Taylor (logChange)
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y] {p q : Law X} {p' q' : Law Y}
    {j k : ℕ} {B d : ℝ} {f : X → ℝ} {u : X → Y}

theorem Moment.lower (h : Moment p k d f) (hd : 0 < d) (hj : 0 < j) (hjk : j ≤ k) :
    Moment p j (2*d) f := by
  refine ⟨by positivity,?_⟩
  have hs (x : X) : d^(k-j) * |f x|^j ≤ d^k + |f x|^k := by
    rcases le_total |f x| d with hx | hx
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx j)
        (pow_nonneg hd.le _)).trans_eq (by rw [← pow_add,Nat.sub_add_cancel hjk])
    refine le_add_of_nonneg_of_le (pow_nonneg hd.le _) ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hx _)
      (pow_nonneg (abs_nonneg _) _)).trans_eq (by rw [← pow_add,Nat.sub_add_cancel hjk])
  apply le_of_mul_le_mul_left _ (pow_pos hd (k-j))
  have he := p.mean_mono hs
  rw [p.mean_const_mul,p.mean_add,p.mean_const] at he
  refine (he.trans (add_le_add le_rfl h.bound)).trans ?_
  rw [← two_mul,mul_pow,mul_left_comm (d^(k-j)),← pow_add,Nat.sub_add_cancel hjk]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hj.ne') (pow_nonneg hd.le _)

theorem Close.lower (h : Close p q k B d) (hd : 0 < d) (hj : 0 < j) (hjk : j ≤ k) :
    Close p q j B (2*d) :=
  ⟨h.nonneg,h.uniform,h.left.lower hd (by omega) (by omega),h.right.lower hd (by omega) (by omega)⟩

theorem Close.send (h : Close p q k B d) (hp : Image p p' u) (hq : Image q q' u)
    (he : ∀ x, logChange p' q' (u x) = logChange p q x) : Close p' q' k B d := by
  refine ⟨h.nonneg,fun y => ?_,?_,?_⟩
  · obtain ⟨x,rfl⟩ := hp.surj y
    rw [he]
    exact h.uniform x
  · rw [← hp.moment,funext he]
    exact h.left
  · rw [← hq.moment,funext he]
    exact h.right

theorem image_equiv (e : X ≃ Y) (he : ∀ x, p.mass x = p'.mass (e x)) :
    Image p p' e := by
  refine Image.of_mean fun g => ?_
  exact Fintype.sum_equiv e _ _ fun x => congrArg (· * g (e x)) (he x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
