module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop

/-! A single-root comparison between any two sufficiently
separated radii. The ordinary loss on the selected windows is
paid by the same underlying bridge. Neither a first-crossing
constant nor a common-stop charge remains among the tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Scaling.Thermal Scaling.Thermal.Length Critical
open Scaling.Thermal.Length.Weak (ghost level target reach level_slide)
open Scaling.Thermal.Length.Weak.Choose (width)
open Scaling.Thermal.Length.Weak.Lower (portion portion_pos)
open NonGaussian.Bridge (response)
open NonGaussian (betaChi)

variable {β d ξ H K h f : ℝ} {s t B L : ℕ}

theorem widths (hw : width L * t ≤ s) : L*t ≤ s ∧ 8*t ≤ s := by
  have h₀ : L+1 ≤ (L+1)^4 := Nat.le_self_pow (by decide) _
  unfold width at hw
  exact ⟨(Nat.mul_le_mul_right t (by omega : L ≤ 1024000 * (L+1)^4)).trans hw,
    (Nat.mul_le_mul_right t (by omega : 8 ≤ 1024000 * (L+1)^4)).trans hw⟩

theorem layers (ht : 1 ≤ t) (hs : 8*t ≤ s) :
    ∃ n : ℕ, 1 ≤ n ∧ n * (8*t) ≤ s ∧ s ≤ n * (16*t) := by
  let n := s / (8*t)
  have h₀ : 0 < 8*t := by omega
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le h₀).mpr (by simpa using hs)
  refine ⟨n,hn,by rw [mul_comm]; exact Nat.mul_div_le s (8*t),?_⟩
  have hm := Nat.mod_lt s h₀
  have he : s % (8*t) + n*(8*t) = s := by rw [mul_comm n]; exact Nat.mod_add_div ..
  have hv : 8*t ≤ n*(8*t) := Nat.le_mul_of_pos_left _ hn
  rw [show n*(16*t) = n*(8*t)+n*(8*t) by ring]
  omega

theorem level_le (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hB : 6 ≤ B)
    (hc : 54 * slidingConstant * Weak.Lower.expense ≤ B) (hb : B*t ≤ s) :
    level β s ≤ level β t := by
  have he : 1 ≤ Weak.Lower.expense := by
    unfold Weak.Lower.expense
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) pointDecayConstant_pos.le)
  have h₀ : slidingConstant ≤ B := by
    linarith only [mul_le_mul_of_nonneg_left he slidingConstant_pos.le,slidingConstant_pos,hc]
  have h₁ : (1:ℝ)^2 * slidingConstant * t ≤ s := by
    rw [one_pow,one_mul]
    exact (mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg _)).trans
      (by exact_mod_cast hb)
  simpa using level_slide hβ ht ((Nat.le_mul_of_pos_left _ (by omega : 0 < B)).trans hb) h₁

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (S : Finset I) (hh : 0 ≤ h)
    (P : Site → I) (p : I → Site) (a : I) (q : Option I → ℝ)

theorem estimate (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hL : 6 ≤ L)
    (hw : width L * t ≤ s) (hB : 6 ≤ B)
    (hC : 54 * slidingConstant * Weak.Lower.expense ≤ B) (hb : B*t ≤ s)
    (hi : interior G P (q ∘ some) β B s) (hd : 0 < d) (hH : 0 < H) (hK : 0 ≤ K)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8)
    (hy : 2 * ((L:ℝ)+3)^2 * slidingConstant * X β t ≤ portion B/8 * X β s)
    (hq : 0 ≤ q) (hv : 0 < q none) (hv' : q none ≤ 1)
    (hf : 0 < f) (hf' : f ≤ level β s * Real.sqrt (q none))
    (ha : p a ∉ box (3*s))
    (hedge : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    (hcap : ∀ i ∈ box (3*s), response (ghost G S hh) q (some (P i)) none ≤ f)
    (hfull : full G (q ∘ some) P β s)
    (h : Tested G S hh P p q β (portion B) d ξ H K f s t L
      (observed G S hh P q s) (threshold β (portion B) s t)) :
    (reach (ghost G S hh) q (some a) none (target p 0 s)).toReal * level β s^2 ≤
      ceiling (portion B) d ξ H K L s t * mean G (q ∘ some) P (box (3*s)) a * f := by
  obtain ⟨hl,h₀⟩ := widths hw
  obtain ⟨n,hn,hn',hn''⟩ := layers ht h₀
  have hs : 6*t ≤ s := by omega
  have hc := portion_pos (show 1 ≤ B by omega)
  have hb' := (Nat.le_mul_of_pos_right B ht).trans hb
  have ht' := hf'.trans (mul_le_mul_of_nonneg_right (level_le hβ ht hB hC hb)
    (Real.sqrt_nonneg _))
  exact step G S hh P p a q hβ ht hs hL hl hw hn hn' hn'' hc hd hH hK hξ hu hy
    hq hv hv' hf ht' ha hedge hcap h
    (Weak.Stop.total G S hh P p a q hβ ht hs hn (by omega) hn' hB hC hb' hi
      hq hv hf.le hf' hcap hfull)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
