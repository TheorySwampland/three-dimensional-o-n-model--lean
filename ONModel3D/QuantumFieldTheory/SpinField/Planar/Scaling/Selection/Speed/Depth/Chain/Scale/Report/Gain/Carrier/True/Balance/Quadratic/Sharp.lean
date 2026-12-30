module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Parcel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Center
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The same clipped layer approximates the original layer in the
first law and the common-window reading of the layer in the second law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Taylor (table logChange)
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {P : Precision} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {i j n k r N : ℕ} {V : Finset Site} {d D : ℝ}

open Gain.Interior (sharp)

theorem bad_log (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (x : ↥V → A) (h : ¬ Gain.Interior.good p q V x) :
    1 ≤ 2*|logChange (table p hp V) (table q hq V) x| := by
  by_contra! ht
  have ha : 0 < entries p V x := hp V x
  have hb : 0 < entries q V x := hq V x
  have he : entries q V x ≤ 2*entries p V x :=
    le_of_not_gt fun hh => (not_le.mpr ht) (heavy (table p hp V) (table q hq V) x hh)
  have hf : entries p V x ≤ 2*entries q V x := by
    by_contra! hh
    have hy := heavy (table q hq V) (table p hp V) x hh
    rw [log_swap,abs_neg] at hy
    exact (not_le.mpr ht) hy
  apply h
  rw [Gain.Interior.good,Meet.contrast,abs_div,abs_of_pos (add_pos ha hb),div_le_iff₀ (add_pos ha hb),abs_le]
  constructor <;> linarith only [he,hf]

theorem Parcel.discard (h : Parcel P (table p hp V) (table q hq V) k n)
    {f : (↥V → A) → ℝ} (hf : ∀ x, |f x| ≤ P.H^j) :
    Moment (table q hq V) k (P.err (j+n)) (fun x => sharp p q V f x - f x) := by
  obtain ⟨t,M,hd,hM⟩ := h
  let g := logChange (table p hp V) (table q hq V)
  have h₁ (x : ↥V → A) : |sharp p q V f x - f x| ≤ P.H^j * (2*|g x|)^t := by
    by_cases hx : Gain.Interior.good p q V x
    · rw [sharp,ite_eq_left hx,sub_self,abs_zero]
      exact mul_nonneg (P.pow_pos _).le (pow_nonneg (by positivity) _)
    rw [sharp,ite_eq_right hx,zero_sub,abs_neg]
    exact (hf x).trans (le_mul_of_one_le_right (P.pow_pos _).le
      (one_le_pow₀ (bad_log hp hq x hx)))
  refine ⟨P.err_nonneg _,?_⟩
  rw [← P.err_mul]
  refine le_trans ?_ (pow_le_pow_left₀
    (mul_nonneg (P.pow_pos _).le (pow_nonneg (mul_nonneg zero_le_two hd.nonneg) _))
    (mul_le_mul_of_nonneg_left hM (P.pow_pos j).le) k)
  refine ((table q hq V).mean_mono (fun x => pow_le_pow_left₀ (abs_nonneg _) (h₁ x) k)).trans ?_
  simp only [mul_pow,← pow_mul,Law.mean_const_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd.bound (by positivity))
    (P.pow_pos _).le

theorem Parcel.approximate (h : Parcel P (table p hp V) (table q hq V) k n)
    (hk : 0 < k) {f g : (↥V → A) → ℝ} (hg : ∀ x, |g x| ≤ P.H^j)
    (he : Moment (table p hp V) k (P.err i) (fun x => f x - g x)) :
    Moment (table q hq V) k (P.err (max (i+1) (j+n)+1)) (fun x => sharp p q V f x - g x) := by
  have hs : Moment (table q hq V) k (P.err (i+1)) (fun x => sharp p q V f x - sharp p q V g x) := by
    have hi := Interior.sharp_moment hp hq V hk (fun x => f x - g x)
    have hu : (fun x => sharp p q V f x - sharp p q V g x) = sharp p q V (fun x => f x - g x) := by
      funext x
      unfold sharp
      split <;> simp
    rw [hu]
    refine ⟨P.err_nonneg _,hi.trans ((mul_le_mul_of_nonneg_left he.bound zero_le_two).trans ?_)⟩
    rw [← P.err_next,mul_pow]
    exact mul_le_mul_of_nonneg_right (((show (2:ℝ) ≤ P.H from (by norm_num : (2:ℝ) ≤ 256).trans P.large)).trans
      (le_self_pow₀ P.one hk.ne')) (pow_nonneg (P.err_nonneg _) _)
  exact hs.chain (h.discard hg) hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
