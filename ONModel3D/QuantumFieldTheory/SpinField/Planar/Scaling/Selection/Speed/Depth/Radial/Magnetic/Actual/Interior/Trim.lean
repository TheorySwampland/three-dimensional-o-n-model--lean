module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A price for bounded tests on small boxes extends to the full
row. Large boxes use the spare polynomial factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp log)
open Reverse (normAt lift center predict Test)
open Reverse (normAt_mono normAt_nonneg)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {k a N s : ℕ} {y H C : ℝ} {F : Reverse.Row A s}

theorem norm_scale (hk : 0 < k) (p : Letters A) (c : ℝ) (f : Test A N) :
    normAt p k (c • f) = |c| * normAt p k f := by
  apply (pow_left_inj₀ (normAt_nonneg _ _ _)
    (mul_nonneg (abs_nonneg _) (normAt_nonneg _ _ _)) hk.ne').mp
  rw [mul_pow,normAt,normAt,Spin.expand_power _ hk,Spin.expand_power _ hk,← integral_const_mul]
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,mul_pow]

theorem trim (hy : 0 < y) (hk : 1 ≤ k) {f : Test A N} (hf : normAt p (2*k) f ≤ 1) :
    ∃ g : Test A N, normAt p (2*k) g ≤ 1 ∧ (∀ x, |g x| ≤ y^(-((3:ℕ):ℝ))) ∧
      normAt p k (f-g) ≤ y^3 := by
  let T := y^(-((3:ℕ):ℝ))
  have hT : 0 < T := by unfold T; positivity
  let g : Test A N := fun x => Spin.cut T (f x)
  have hcut (x : ℝ) : |Spin.cut T x| ≤ |x| := by
    exact abs_le.mpr ⟨(le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hT.le)
      (neg_abs_le x)).trans (le_max_right _ _),
      max_le ((neg_nonpos.mpr hT.le).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self _))⟩
  refine ⟨g,le_trans ?_ hf,fun x => Spin.cut_bound hT.le _,?_⟩
  · have hk₀ : 0 < 2*k := by omega
    refine (pow_le_pow_iff_left₀ (normAt_nonneg _ _ _) (normAt_nonneg _ _ _) hk₀.ne').mp ?_
    rw [normAt,normAt,Spin.expand_power _ hk₀,Spin.expand_power _ hk₀]
    exact integral_mono (Spin.word_function_integrable p fun x => |g x|^(2*k))
      (Spin.word_function_integrable p fun x => |f x|^(2*k))
      fun _ => pow_le_pow_left₀ (abs_nonneg _) (hcut _) _
  have ht := Spin.cut_moment (p := p) hT f hk 1
  rw [pow_one] at ht
  refine ht.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀
    (normAt_nonneg _ _ _) hf 2) hT.le).trans_eq ?_)
  rw [one_pow,one_div,show T = (y^3)⁻¹ by rw [← Real.rpow_natCast]; exact Real.rpow_neg hy.le _,inv_inv]

theorem extend (hy : 0 < y) (hk : 1 ≤ k) (hH : 1 ≤ H) (hC : 0 ≤ C)
    (hs : H*(1+(y^3)⁻¹+(1-log y)) ≤ s)
    (hF : Reverse.Cost p k a y⁻¹ F)
    (hsmall : ∀ N : ℕ, ∀ h : N ≤ s, H*(1+(N:ℝ)+(1-log y)) ≤ s →
      ∀ f : Test A N, normAt p (2*k) f ≤ 1 → (∀ x, |f x| ≤ y^(-((3:ℕ):ℝ))) →
        |F (lift h f)| ≤ C*(1+N)^(a+1)) :
    Reverse.Cost p (2*k) (a+1) (C+y^2) F := by
  refine ⟨hF.zero,fun N h f => ?_⟩
  have hN : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h₀ := hF.bound N h
  have h₁ (g : Test A N) (hg : normAt p (2*k) g ≤ 1) :
      |F (lift h g)| ≤ (C+y^2)*(1+N)^(a+1) := by
    rw [add_mul]
    by_cases hn : (N:ℝ) ≤ (y^3)⁻¹
    · obtain ⟨u,hu,hb,hr⟩ := trim hy hk hg
      have hsize := (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hn) le_rfl)
        (zero_le_one.trans hH)).trans hs
      have he : F (lift h g) = F (lift h u)+F (lift h (g-u)) := by
        rw [map_sub,map_sub,add_sub_cancel]
      rw [he]
      refine (abs_add_le _ _).trans (add_le_add (hsmall N h hsize u hu hb) ((h₀ _).trans ?_))
      refine (mul_le_mul_of_nonneg_left hr (by positivity :
        0 ≤ y⁻¹*(1+(N:ℝ))^a)).trans ?_
      rw [show y⁻¹*(1+(N:ℝ))^a*y^3 = y^2*(1+N)^a by field_simp]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by omega)) (by positivity)
    have h₂ : y⁻¹ ≤ y^2*(1+N) := by
      have h₃ : (y^3)⁻¹ ≤ 1+(N:ℝ) := (not_le.mp hn).le.trans (le_add_of_nonneg_left zero_le_one)
      exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left h₃ (sq_nonneg y))
    refine le_add_of_nonneg_of_le (by positivity) ((h₀ _).trans ?_)
    refine (mul_le_of_le_one_right (by positivity) ((normAt_mono p
      (show k ≤ 2*k by omega) g).trans hg)).trans ?_
    rw [pow_succ' (1+(N:ℝ)) a,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  rcases (normAt_nonneg p (2*k) f).eq_or_lt with hz | hn
  · rw [← hz,mul_zero]
    exact (h₀ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      ((normAt_mono p (show k ≤ 2*k by omega) f).trans_eq hz.symm))
  have hb := h₁ ((normAt p (2*k) f)⁻¹ • f) (by
    rw [norm_scale (by omega),abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])
  rw [map_smul,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hn),inv_mul_le_iff₀ hn] at hb
  exact hb.trans_eq (mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
