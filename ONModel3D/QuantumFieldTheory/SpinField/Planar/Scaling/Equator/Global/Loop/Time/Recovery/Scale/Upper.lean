module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Scale.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Scale.Bracket
import Mathlib.Tactic.Linarith

/-! # Undo time averaging inside a window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Selection UniqueCFT.Selection.Loop Set

theorem inverse {α τ a b A C K D : ℝ} {f φ : ℝ → ℝ}
    (ha : 0 < α) (hτ : τ ∈ Ioc (0:ℝ) 1) (hab : a ≤ b)
    (hA : -A ≤ a) (hB : b ≤ A) (hf : Measurable f)
    (hc : ∃ g, Continuous g ∧ ∀ x : ℝ, |f x| ≤ g x)
    (hw : ∀ x, Weighted α f x) (hφ : TimeTest φ) (hp : ∀ s, 0 ≤ φ s)
    (hC : 0 < C) (hψ : ∀ s ∈ Icc (-1:ℝ) 1, |correctedTest (α*τ) φ s| ≤ C/τ^2)
    (hK : 0 ≤ K) (hg : (∫ x in -(A+2)..A+2, |smooth α f x|) ≤ K)
    (hD : 0 ≤ D) (hd : ∀ s, -D ≤ f s) (hi : ∀ u v, IntervalIntegrable f volume u v) :
    |∫ x in a..b, f x| ≤ 2*(C/τ^2)*K + 2*D*τ := by
  have h₁ : (-1:ℝ) ≤ 1 := by norm_num
  have mass (c : ℝ) : (∫ s in Ioc (-1:ℝ) 1, φ s * c) = c := by
    rw [integral_mul_const,← intervalIntegral.integral_of_le h₁,hφ.mass,one_mul]
  have htest (c : ℝ) : IntegrableOn (fun s => φ s * c) (Ioc (-1:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h₁).mp
      ((hφ.smooth.continuous.intervalIntegrable _ _).mul_const c)
  have h₀ := hτ.1
  obtain ⟨hl,hr⟩ := hτ
  have hbr := bracket h₀ hi hD hd hab
  rw [abs_le]
  constructor
  · rcases le_total (b-a) (2*τ) with hu|hu
    · have hn : 0 ≤ 2*(C/τ^2)*K := by positivity
      linarith only [short hi hD hd hab hu,hn]
    have hs : a+τ ≤ b-τ := by linarith only [hu]
    have ht := (abs_le.mp (test_bound ha ⟨hl,hr⟩ hs (by linarith only [hA,hl])
      (by linarith only [hB,hl]) hf hc hw hφ hC hψ hK hg)).1
    have hj := (interval_test ha hl hs hf hc hw hφ).1
    have hm := integral_mono_ae hj (htest ((∫ x in a..b, f x) + 2*D*τ)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
      exact mul_le_mul_of_nonneg_left ((hbr s hs').2 hu) (hp s))
    rw [mass,← intervalIntegral.integral_of_le h₁] at hm
    linarith only [ht,hm]
  have hs : a-τ ≤ b+τ := by linarith only [hab,hl]
  have ht := (abs_le.mp (test_bound ha ⟨hl,hr⟩ hs (by linarith only [hA,hr])
    (by linarith only [hB,hr]) hf hc hw hφ hC hψ hK hg)).2
  have hj := (interval_test ha hl hs hf hc hw hφ).1
  have hm := integral_mono_ae (htest ((∫ x in a..b, f x) - 2*D*τ)) hj (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    exact mul_le_mul_of_nonneg_left (hbr s hs').1 (hp s))
  rw [mass,← intervalIntegral.integral_of_le h₁] at hm
  linarith only [ht,hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
