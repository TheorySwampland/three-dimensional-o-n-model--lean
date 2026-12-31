module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! At the central field subtract its value times the partition function. The real test bound may include a contact singularity. Only the approximation error must be small in absolute value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter Real Set
open scoped Topology
open scoped Classical

open Expansion (Series interpolation)

variable {f : ℝ → ℝ} {u : Ultrafilter ℕ} {K E t h D ε B : ℝ}

theorem interpolate (n : ℕ) (hn : 2 ≤ n) :
    ∃ C ≥ (1:ℝ), ∀ {h E K : ℝ} {f : ℝ → ℝ}, h ∈ Ioc (0:ℝ) (1/2) →
    1 ≤ E → K*h^n ≤ 1 → Series K f →
    (∀ t : ℝ, |t| ≤ 1/2 → |f t| ≤ 2*E) →
    ∀ t : ℝ, |t| ≤ h → |f t-f 0| ≤ C*E*|t|/h := by
  obtain ⟨A,hA,ha⟩ := interpolation hn
  refine ⟨6*A,by linarith only [hA],?_⟩
  intro h E K f hh he hk hs hf t ht
  have hp := hh.1
  have h₀ := hs.nonneg
  obtain ⟨hd,hr⟩ := ha hp hh.2 h₀ (by positivity) hs hf
  have hx := hr t (ht.trans hh.2)
  have hy : A*(2*E+K*h^n)/h^2*t^2 ≤ A*(2*E+K*h^n)/h*|t| := by
    rw [← sq_abs t,sq |t|,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A*(2*E+K*h^n)/h^2)).trans_eq
      (by field_simp)
  have hz := mul_le_mul_of_nonneg_right hd (abs_nonneg t)
  rw [← abs_mul] at hz
  refine (abs_sub_le (f t) (f 0+deriv f 0*t) (f 0)).trans ?_
  rw [← sub_sub,add_sub_cancel_left]
  refine ((add_le_add (hx.trans hy) hz).trans_eq
    (show _ = (2*A)*(2*E+K*h^n)*|t|/h by ring)).trans ?_
  apply div_le_div_of_nonneg_right _ hp.le
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (show 2*E+K*h^n ≤ 3*E by
    linarith only [hk,he]) (show 0 ≤ A by linarith only [hA])]

structure Model (u : Ultrafilter ℕ) (Y : ℝ → ℝ) (K D ε : ℝ) : Prop where
  fit : ∃ W : ℕ → ℝ → ℝ, (∀ᶠ i in u, Series K (W i)) ∧
    ∀ t : ℝ, |t| ≤ 1/2 → ∀ᶠ i in u,
    |W i t| ≤ D*(|Y t-Y 0|+ε) ∧ |Y t-Y 0| ≤ D*|W i t| + ε

theorem values (n : ℕ) (hn : 2 ≤ n) (hD : 1 ≤ D) :
    ∃ C ≥ (1:ℝ), ∀ {u : Ultrafilter ℕ} {Y : ℝ → ℝ} {h E K ε : ℝ},
    h ∈ Ioc (0:ℝ) (1/2) → 1 ≤ E → ε ∈ Icc (0:ℝ) 1 →
    K*h^n ≤ 1 → Model u Y K D ε →
    (∀ t : ℝ, |t| ≤ 1/2 → |Y t-Y 0| ≤ E) →
    ∀ t : ℝ, |t| ≤ h → |Y t-Y 0| ≤ C*(ε + E*|t|/h) := by
  obtain ⟨A,hA,ha⟩ := interpolate n hn
  have hd := zero_lt_one.trans_le hD
  refine ⟨D^2 + 1 + 2*A*D^2,by nlinarith only [sq_nonneg D,mul_nonneg (zero_le_one.trans hA) (sq_nonneg D)],?_⟩
  intro u Y h E K ε hh he hε hk hm hf t ht
  obtain ⟨W,hs,hw⟩ := hm.fit
  have h₁ : 1 ≤ D*(2*E) := one_le_mul_of_one_le_of_one_le hD (by linarith only [he])
  have h₂ := uniform_tests hs (zero_lt_one.trans_le h₁) (fun s h' =>
    (hw s h').mono fun i hi => hi.1.trans
      (mul_le_mul_of_nonneg_left (by linarith only [he,hε.2,hf s h']) hd.le))
  obtain ⟨i,hi,hi',hi₀,hi₁⟩ := (hs.and (h₂.and ((hw 0 (by norm_num)).and
    (hw t (ht.trans hh.2))))).exists
  have hv := ha hh h₁ hk hi hi' t ht
  have hz := hi₀.1
  rw [sub_self,abs_zero,zero_add] at hz
  have hb := abs_sub_abs_le_abs_sub (W i t) (W i 0)
  refine hi₁.2.trans ?_
  have hp := hh.1
  have hε' := hε.1
  have h₃ : A*(D*(2*E))*|t|/h = 2*A*D*(E*|t|/h) := by ring
  rw [h₃] at hv
  linarith only [mul_le_mul_of_nonneg_left
    (show |W i t| ≤ D*ε + 2*A*D*(E*|t|/h) by linarith only [hb,hz,hv]) hd.le,
    show 0 ≤ (D^2+1)*(E*|t|/h) by positivity,show 0 ≤ 2*A*D^2*ε by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
