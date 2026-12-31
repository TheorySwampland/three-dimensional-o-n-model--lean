module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Shoulder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A great circle through the pivot gives a straight line through
the origin. The constant term after recentering on a shoulder is
small compared to its width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Real Metric Set Pivot
open Strong.Taper (real_re real_im)

variable {r t a e p l : ℝ} {D B U : Set ℂ}

def OnSide (D U : Set ℂ) (r d : ℝ) : Prop :=
  CircleOn D U r ∨ ∃ p : ℝ, |p| ≤ d ∧ ∀ z ∈ U, z ∈ D ↔ z.im < p*z.re

theorem OnSide.restrict {d : ℝ} (h : OnSide D B r d) (hi : U ⊆ B) : OnSide D U r d := by
  rcases h with hc|⟨p,hp,he⟩
  · exact .inl (hc.restrict hi)
  exact .inr ⟨p,hp,fun z hz => he z (hi hz)⟩

theorem OnSide.congr {d : ℝ} (h : OnSide D U r d) (hi : B ∩ U = D ∩ U) : OnSide B U r d := by
  rcases h with hc|⟨p,hp,he⟩
  · left
    unfold CircleOn
    rw [hi]
    exact hc
  refine .inr ⟨p,hp,fun z hz => Iff.trans ?_ (he z hz)⟩
  simpa only [mem_inter_iff,hz,and_true] using Set.ext_iff.mp hi z

theorem turn_line (hp : |p| ≤ 1/10^18) (hl : |l| ≤ 1/10^15) :
    ∃ q : ℝ, |q| ≤ 1/10^13 ∧
      ∀ z : ℂ, (spin (-l) z).im < p*(spin (-l) z).re ↔ z.im < q*z.re := by
  have hh := spin_delta_re (-l) 1
  have hi := spin_delta_im (-l) 1
  simp only [spin_re,Complex.one_re,Complex.one_im,mul_one,mul_zero,sub_zero,norm_one,abs_neg] at hh
  simp only [spin_im,Complex.one_re,Complex.one_im,mul_one,mul_zero,zero_add,sub_zero,norm_one,abs_neg] at hi
  have hc : |cos (-l)| ≤ 1 := abs_cos_le_one _
  have hb := mul_le_mul hp hc (abs_nonneg _) (by norm_num)
  have hs := mul_le_mul hp (hi.trans hl) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hb hs
  have hd : 1/2 ≤ cos (-l)+p*sin (-l) := by
    linarith only [(abs_le.mp (hh.trans hl)).1,(abs_le.mp hs).1]
  have ht : 0 < cos (-l)+p*sin (-l) := by linarith only [hd]
  refine ⟨(p*cos (-l)-sin (-l))/(cos (-l)+p*sin (-l)),?_,?_⟩
  · rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact (abs_sub _ _).trans (by linarith only [hb,hi.trans hl,hd])
  intro z
  rw [spin_re,spin_im,div_mul_eq_mul_div,lt_div_iff₀ ht]
  constructor <;> intro h <;> linarith only [h]

theorem OnSide.swing (h : OnSide D B r (1/10^18)) (hl : |l| ≤ 1/10^15)
    (hi : ∀ z ∈ U, spin (-l) z ∈ B) : OnSide (Pivot.swing D l) U r (1/10^13) := by
  rcases h with hc|⟨p,hp,he⟩
  · exact .inl (hc.swing hi)
  obtain ⟨q,hq,hh⟩ := turn_line hp hl
  exact .inr ⟨q,hq,fun z hz => (he _ (hi z hz)).trans (hh z)⟩

theorem OnSide.shoulder {d : ℝ} (h : OnSide D (sides t a e) r d)
    (hd : d ≤ 1/10^13) (hs : Pivot.Slope D r) (hf : Thin D r) (he : |e| = 1) (ha : 0 < a)
    (ht : t ∈ Icc 0 (10^12*a)) (hr : a ≤ r) (hb : sides t a e ⊆ ball 0 r) :
    Orbit.Shoulder D (t:ℂ) 1 a e := by
  rcases h with hc|⟨p,hp,hh⟩
  · exact .inl (circular_shoulder hs hf he ha ht hr hb hc)
  refine .inr ⟨p,p*t,by linarith only [hp,hd],?_,?_⟩
  · rw [abs_mul,abs_of_nonneg ht.1]
    linarith only [mul_le_mul (hp.trans hd) ht.2 ht.1 (by norm_num),ha]
  intro z hz
  rw [hh z (sides_band ha hz),real_re,real_im (Complex.ofReal_im _),Complex.ofReal_re]
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
