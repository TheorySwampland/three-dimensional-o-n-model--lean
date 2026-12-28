module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Interpolate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterate on each observed block separately so that the scale of
every descendant stays below the approximation cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.Susceptibility.Average (Rotor)
open NonGaussian (betaChi)
open NonGaussian.Relative (block duration duration_pos Ratio)
open NonGaussian.Threshold (free_at_chi)
open Time.Average (moment spaced)
open Twist.Row.Retain.Weak (subscale)

variable {V E : Type} {μ : Trail.Weight V →ₗ[ℝ] ℝ} {P : Site → V} {A : Finset Site}
    {N m n j s : ℕ} {ρ C a Z U f θ : ℝ} {o y : Site}

theorem top_moment (hr : Ratio (XY.freeState betaChi) ρ m n j 1 C)
    (hm : 0 < m) (hn : 1 ≤ n) (ha : 0 < a) (hc : C*a*4^m = 1)
    (hZ : 0 < Z) (hU : 0 < U) (hμ : Monotone μ)
    (hs : s ≤ N) (ho : block o s ⊆ A)
    (hbase : ∀ i ∈ A, μ (Trail.time (P i)) ≤ a * Z * U^m)
    (hsep : ∀ l ≥ j, n+(l+1) ≤ N → ∀ b, block b (n+(l+1)) ⊆ A →
      spaced μ P (block b (n+(l+1))) m (2^l) y ≤
        a * Z * (U * duration (XY.freeState betaChi) ρ (n+(l+1)))^m) :
    moment μ P (block o s) m ≤ Z*(U * duration (XY.freeState betaChi) ρ s / 4)^m := by
  have ht := Time.Average.iterate free_at_chi hr hμ
    (show 0 ≤ a * Z * U^m by positivity) hm hn
    (fun i hi => hbase i (ho hi)) (t := y)
    (fun l hl b hb => (hsep l hl ((subscale hb).trans hs) b (hb.trans ho)).trans_eq
      (by rw [mul_pow,← mul_assoc]))
    (Finset.Subset.refl (block o s))
  refine ht.trans_eq ?_
  rw [div_pow,← mul_div_assoc,eq_div_iff (by positivity)]
  calc
    _ = C*a*4^m * (Z*(U*duration (XY.freeState betaChi) ρ s)^m) := by rw [mul_pow]; ring
    _ = _ := by rw [hc,one_mul]

variable [DecidableEq V] [Fintype V] [Fintype E] {R : Rotor V E}

theorem Reduced.halve (h : Reduced R P A N m n j ρ f θ U a)
    (hr : Ratio (XY.freeState betaChi) ρ m n j 1 C)
    (hm : 0 < m) (hn : 1 ≤ n) (ha : 0 < a) (hc : C*a*4^m = 1)
    (hf : 0 < f) (hθ : 0 < θ) (hu : 1 ≤ U)
    (hs : 1 ≤ a*U) (hh : 2 ≤ a*θ*U)
    (hcap : ∀ y ∈ A, R.moment (P y) 1 ≤ f) :
    Control R P A N m ρ f θ (U/2) := by
  have hU := zero_lt_one.trans_le hu
  have hu' := le_self_pow₀ hu hm.ne'
  have hf' : f ≤ a*f*U^m := by
    rw [mul_right_comm a]
    exact le_mul_of_one_le_left hf.le (hs.trans (mul_le_mul_of_nonneg_left hu' ha.le))
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hu' (mul_nonneg ha.le hθ.le))
  intro s hN o ho
  let d := U * duration (XY.freeState betaChi) ρ s / 4
  have hd : 0 < d := div_pos (mul_pos hU (duration_pos free_at_chi ρ s)) (by norm_num)
  have hd' : U / 2 * duration (XY.freeState betaChi) ρ s = 2*d := by unfold d; ring
  rw [hd']
  constructor
  · intro y hy k hk
    have hz : moment (Mark.fromSite R (P y)) P (block o s) 0 ≤ f*d^0 := by
      simpa only [moment,pow_zero,mul_one,Mark.fromSite_one] using hcap y hy
    rcases k.eq_zero_or_pos with hk'|hk'
    · simpa only [hk',pow_zero] using hz
    refine interpolate (Mark.fromSite_mono R (P y)) hd hf.le hk' (Nat.zero_le _) hk hz ?_
    refine top_moment hr hm hn ha hc hf hU (Mark.fromSite_mono R (P y)) hN ho
      (y := y) (fun i _ => ?_) ?_
    · refine ((Mark.fromSite_mono R (P y) (Trail.time_le (P i))).trans ?_).trans hf'
      rw [Mark.fromSite_one]
      exact hcap y hy
    exact fun l hl hN' b hb => ((h _ hN' b hb).2 l hl rfl y hy).1
  intro k hk hk'
  have ho' : o ∈ A := ho (NonGaussian.Encounter.mem_cube.mpr fun i =>
    ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩)
  have hz : moment (Trail.expectation R) P (block o s) 1 ≤ θ*d^1 := by
    rw [pow_one]
    exact (h s hN o ho).1
  refine interpolate (Trail.expectation_mono R) hd hθ.le hk hk hk' hz ?_
  refine top_moment hr hm hn ha hc hθ hU (Trail.expectation_mono R) hN ho
    (y := o) (fun i _ => ?_) ?_
  · rw [Trail.first]
    exact (mul_le_of_le_one_right zero_le_two (XY.Current.fourier_le_one _ _ _)).trans hh'
  exact fun l hl hN' b hb => ((h _ hN' b hb).2 l hl rfl o ho').2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
