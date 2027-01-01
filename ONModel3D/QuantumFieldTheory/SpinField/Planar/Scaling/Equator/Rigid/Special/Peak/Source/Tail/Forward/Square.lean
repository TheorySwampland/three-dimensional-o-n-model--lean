module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Interpolation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Square substitution uses only nonnegative field amplitudes. The odd derivative cancels between the two square roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter Real Set
open scoped Topology
open scoped Classical

open Expansion (Series interpolation)

variable {K E h t ε : ℝ} {X Y : ℝ → ℝ}

theorem square (a : Series K X) : Series K (fun t => X (t^2)) := by
  have hK := a.nonneg
  obtain ⟨c,hc,hs⟩ := a
  let d (n : ℕ) := if n % 2 = 0 then c (n / 2) else 0
  refine ⟨d,fun n => ?_,fun t ht => ?_⟩
  · unfold d
    split
    · exact hc _
    rwa [abs_zero]
  have hi : Function.Injective (fun k : ℕ => 2*k) := by intro i j h; dsimp only at h; omega
  apply (hi.hasSum_iff ?_).mp
  · have he : |t^2| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) ht (by norm_num)
    refine (hs (t^2) he).congr_fun fun n => ?_
    simp [d,pow_mul]
  intro n hn
  have he : n % 2 ≠ 0 := by
    intro h
    exact hn ⟨n/2,by dsimp only; omega⟩
  simp [d,he]

theorem forward {n : ℕ} (hn : 2 ≤ n) :
    ∃ C ≥ (1:ℝ), ∀ {h K E ε : ℝ} {X Y : ℝ → ℝ}, h ∈ Ioc (0:ℝ) (1/2) →
      0 ≤ E → 0 ≤ ε → K*h^n ≤ E → ε ≤ E → Series K X →
      (∀ t ∈ Icc (0:ℝ) (1/2), |X t - Y t| ≤ ε ∧ |Y t| ≤ E) →
      ∀ t ∈ Icc (0:ℝ) (1/4), |Y t-Y 0| ≤ C*E/h^2*t + 2*ε := by
  obtain ⟨A,hA,ha⟩ := interpolation hn
  refine ⟨3*A,by linarith only [hA],?_⟩
  intro h K E ε X Y hh he hε hk hr hx hy t ht
  have hf : ∀ v : ℝ, |v| ≤ 1/2 → |X (v^2)| ≤ 2*E := by
    intro v hv
    have hv' : v^2 ≤ 1/2 := by
      rw [← sq_abs]
      nlinarith only [hv,abs_nonneg v]
    obtain ⟨h₁,h₂⟩ := hy _ ⟨sq_nonneg _,hv'⟩
    linarith only [hr,h₁,h₂,abs_sub_abs_le_abs_sub (X (v^2)) (Y (v^2))]

  have hu := (ha hh.1 hh.2 hx.nonneg (by positivity) (square hx) hf).2
  have hs : |√t| ≤ 1/2 := by
    rw [abs_of_nonneg (sqrt_nonneg _),sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [ht.2]⟩
  have hu₁ := hu _ hs
  have hu₂ := hu (-√t) (by rwa [abs_neg])
  rw [sq_sqrt ht.1] at hu₁
  rw [neg_sq,sq_sqrt ht.1,mul_neg] at hu₂
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true] at hu₁ hu₂
  have hw := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 2*E+K*h^n ≤ 3*E from by linarith only [hk])
      (zero_le_one.trans hA)) (sq_nonneg h)) ht.1
  have h₁ := (hy t ⟨ht.1,by linarith only [ht.2]⟩).1
  have h₂ := (hy 0 (by constructor <;> norm_num)).1
  rw [show A*(3*E) = 3*A*E by ring] at hw
  rw [abs_le] at h₁ h₂ hu₁ hu₂ ⊢
  constructor <;> linarith only [h₁,h₂,hu₁,hu₂,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
