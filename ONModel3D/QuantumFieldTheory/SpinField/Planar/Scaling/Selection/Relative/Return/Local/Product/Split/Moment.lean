module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Interpolation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Unweight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After normalizing the two factors, interpolation gives an
exponential gap bound in every finite output moment. The adjusted
moments of the remote factors enter as a product. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion
open Recovery.Layer.Band.Tree (combine)
open LocalTest (regular times times_unit finite_step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A}
    {hk : K.push q = q} {e : Estimates hk}

private theorem defect_double (n j p : ℕ) (hp : 2 ≤ p) (f g : regular hk) :
    moment (2*p) (defect e n j f g) ≤ 2 * (moment (4*p) f * moment (4*p) g) := by
  let a := finite_step e (box j) (times f g)
  let b := times (finite_step e (box n) f) (finite_step e (box j) g)
  have hneg : moment (2*p) (-b) = moment (2*p) b := by
    rw [← neg_one_smul ℝ b,moment_smul,norm_neg,norm_one,one_mul]
  have ha : moment (2*p) a ≤ moment (4*p) f * moment (4*p) g := by
    simpa only [← Nat.mul_assoc] using
      (moment_step e (box j) (2*p) (times f g)).trans (moment_product (2*p) f g)
  have hb : moment (2*p) b ≤ moment (4*p) f * moment (4*p) g := by
    have hb' : moment (2*p) b ≤ moment (4*p) (finite_step e (box n) f) *
        moment (4*p) (finite_step e (box j) g) := by
      simpa only [← Nat.mul_assoc] using
        moment_product (2*p) (finite_step e (box n) f) (finite_step e (box j) g)
    refine hb'.trans ?_
    exact mul_le_mul (moment_step e (box n) _ f) (moment_step e (box j) _ g)
      (moment_nonneg ..) (moment_nonneg ..)
  change moment (2*p) (a-b) ≤ _
  rw [sub_eq_add_neg]
  refine ((moment_add (show 1 ≤ 2*p by omega) a (-b)).trans
    (add_le_add ha (hneg.trans_le hb))).trans_eq ?_
  ring

set_option maxHeartbeats 600000 in
theorem finite_group_moment (he : Screen e) (p : ℕ) (hp : 2 ≤ p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {l n j N : ℕ}, l+16 ≤ n → 17 ≤ n → n ≤ j → j ≤ N →
      ∀ (f : regular hk) (g : List (regular hk)),
        Supported (box (combine l r)) f →
        (∀ u ∈ g, Supported (box (combine N r) \ box (combine n r)) u) →
        moment p (defect e n j f (product e g)) ≤
          C*(1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-l))) * moment (4*p) f *
            (g.map fun u => moment (2^g.length*(4*p)) u).prod := by
  obtain ⟨C,c,hC,hc,h⟩ := finite_group he
  let D := C+2+(2:ℝ)^(2*p)
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hD : 1 ≤ D := by
    have hpow : 0 ≤ (2:ℝ)^(2*p) := by positivity
    dsimp only [D]
    linarith
  refine ⟨D,c/(2*p),zero_lt_one.trans_le hD,by positivity,?_⟩
  intro l n j N hl hn hj hN f g hf hg
  let G := product e g
  let H := defect e n j f G
  let m₀ := moment (4*p) f * moment (4*p) G
  let s := c*((n:ℝ)-l)
  have hs : 0 ≤ s := mul_nonneg hc.le
    (sub_nonneg.mpr (Nat.cast_le.mpr (show l ≤ n by omega)))
  have hm : 0 ≤ m₀ := mul_nonneg (moment_nonneg ..) (moment_nonneg ..)
  have hlow : moment 1 H ≤ (C*(1+(n:ℝ))+2)*Real.exp (-s)*m₀ := by
    have hG := product_supported e g hg
    have h₁ := h hl hn hj hN f [G] hf (fun u hu => by
      have hu' : u = G := by simpa only [List.mem_singleton] using hu
      simpa only [hu'] using hG)
    change moment 1 (defect e n j f (times G (Meet.Restart.Layer.unitTest e))) ≤
      (C*(1+(n:ℝ))+2)*Real.exp (-s)*moment 4 f*(moment 4 G*1) at h₁
    have hu : times G (Meet.Restart.Layer.unitTest e) = G := times_unit e G
    rw [hu,mul_one,mul_assoc] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (moment_mono (by omega : 4 ≤ 4*p) f)
        (moment_mono (by omega : 4 ≤ 4*p) G) (moment_nonneg ..) (moment_nonneg ..)) (by positivity))
  have hhigh : moment (2*p) H ≤ 2*m₀ := defect_double n j p hp f G
  let B := D*(1+(n:ℝ))
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hD
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  let t := Real.exp (-s/(2*p))
  have htm : 0 ≤ t := (Real.exp_pos _).le
  have hmain : moment p H ≤ B*t*m₀ := by
    by_cases hzero : m₀ = 0
    · rw [hzero,mul_zero]
      exact (moment_mono (by omega : p ≤ 2*p) H).trans (by simpa only [hzero,mul_zero] using hhigh)
    have hpos : 0 < m₀ := lt_of_le_of_ne hm (Ne.symm hzero)
    let Y := m₀⁻¹ • H
    have hy (a : ℕ) : moment a Y = m₀⁻¹ * moment a H := by
      rw [moment_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm)]
    have hinv (a : ℝ) : m₀⁻¹ * (a*m₀) = a := by rw [mul_left_comm,inv_mul_cancel₀ hzero,mul_one]
    have hy₁ : moment 1 Y ≤ (C*(1+(n:ℝ))+2)*Real.exp (-s) := by
      rw [hy]
      exact (mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hm)).trans_eq (hinv _)
    have hy₂ : moment (2*p) Y ≤ 2 := by
      rw [hy]
      exact (mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr hm)).trans_eq (hinv _)
    let u := Real.exp (s/(4*p))
    have hu : 0 < u := Real.exp_pos _
    have hu₁ : 1 ≤ u := Real.one_le_exp (div_nonneg hs (by positivity))
    have hu₂ : u^(2*p) = Real.exp (s/2) := by
      dsimp only [u]
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      field_simp [hp₀.ne']
      ring
    have ht₂ : t^p = Real.exp (-s/2) := by
      dsimp only [t]
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp [hp₀.ne']
    have hY := Insertion.split_moment Y hp (u := 1) (v := u) le_rfl hu₁
    rw [one_mul,one_mul] at hY
    have h₁ : u^(2*p)*moment 1 Y ≤ (C*(1+(n:ℝ))+2)*Real.exp (-s/2) := by
      refine (mul_le_mul_of_nonneg_left hy₁ (pow_nonneg hu.le _)).trans_eq ?_
      rw [hu₂,mul_left_comm,← Real.exp_add]
      congr 2
      ring
    have h₂ : (moment (2*p) Y/u)^(2*p) ≤ (2:ℝ)^(2*p)*Real.exp (-s/2) := by
      refine (pow_le_pow_left₀ (div_nonneg (moment_nonneg ..) hu.le)
        (div_le_div_of_nonneg_right hy₂ hu.le) _).trans_eq ?_
      rw [div_pow,hu₂,div_eq_mul_inv,← Real.exp_neg]
      congr 2
      ring
    have hb₀ : C*(1+(n:ℝ))+2+(2:ℝ)^(2*p) ≤ B := by
      dsimp only [B,D]
      nlinarith only [mul_nonneg (show 0 ≤ 2+(2:ℝ)^(2*p) by positivity) (Nat.cast_nonneg (α := ℝ) n)]
    have hpow : moment p Y ^ p ≤ (B*t)^p := by
      refine (hY.trans (add_le_add h₁ h₂)).trans ?_
      rw [← add_mul,mul_pow,ht₂]
      exact mul_le_mul_of_nonneg_right (hb₀.trans (le_self_pow₀ hB (by omega))) (Real.exp_pos _).le
    have hyb := (pow_le_pow_iff_left₀ (moment_nonneg ..)
      (mul_nonneg (zero_le_one.trans hB) htm) (by omega : p ≠ 0)).mp hpow
    have hyb' : m₀⁻¹ * moment p H ≤ B*t := (hy p).symm.trans_le hyb
    have hyb'' := mul_le_mul_of_nonneg_right hyb' hm
    rwa [mul_right_comm,inv_mul_cancel₀ hzero,one_mul] at hyb''
  have hts : t = Real.exp (-((c/(2*p))*((n:ℝ)-l))) := by
    dsimp only [t,s]
    rw [div_mul_eq_mul_div,neg_div]
  have hprod := product_moment e g (p := 4*p) (P := 2^g.length*(4*p)) (by omega) le_rfl
  refine hmain.trans ?_
  rw [hts]
  change (B * Real.exp (-((c/(2*p))*((n:ℝ)-l)))) *
    (moment (4*p) f * moment (4*p) G) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod
    (mul_nonneg (mul_nonneg (zero_le_one.trans hB) (Real.exp_pos _).le) (moment_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
