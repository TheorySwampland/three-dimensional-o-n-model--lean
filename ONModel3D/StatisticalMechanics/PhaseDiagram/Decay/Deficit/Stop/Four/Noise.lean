module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Peak

/-! Comparison of the observed scalar square function with the numerator used by the drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (lowMass shifted Mark Layout)

variable {V : Type} [Fintype V] [DecidableEq V] {K m d : ℕ}
  {site : Fin K → V} {I : Option (Set V)}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : Walk μ K}
  {S : Low.Stop T} {Q : V → Ω → ℝ} {v : Fin K → Record K → Ω → ℝ}
  {γ : Fin K → Record K → ℝ} {ξ : Record K}

variable {Λ : Scale V} {J : ℕ} {τ : ℝ} {B : One.Column S V}

open Table.Partition Table.Partition.Series

omit [Fintype V] [DecidableEq V] in
theorem glow_zero {k : Fin K} (hm : T.mass k.val ξ ≠ 0) (x : Fin 0 → V) :
    T.glow Q (fun _ => 1) k ξ ⟨0,x⟩ = 0 := by
  rw [Walk.glow,show (univ : Finset (Fin 0)) = ∅ by simp]
  simp [noiseTerm,corrected,Series.mul_empty,Ladder.const_apply,Series.cut,Ladder.slope,
    Walk.moments_empty,Walk.mean_one hm,Walk.drift]

omit [Fintype V] [DecidableEq V] in
theorem shock_zero (hF : B.F = fun _ => 1) (k : Fin K) (x : Entry V) (hx : x.1 = 0) :
    B.observed ξ k x () = 0 := by
  obtain ⟨r,x⟩ := x
  change r = 0 at hx
  subst r
  by_cases hk : k.val < S.time ξ
  · simp [One.Column.observed,One.Column.shock,One.Column.glow,hF,Low.upTo_of_lt hk,
      glow_zero (S.mass_ne hk.le)]
  · simp [One.Column.observed,One.Column.shock,One.Column.glow,Low.upTo_of_ge hk]

omit [Fintype V] in
theorem trim_pulse (hF : B.F = fun _ => 1) :
    Lift.pulse B.site m J Λ I (B.observed ξ) =
      Lift.pulse B.site m J Λ (trim I) (B.observed ξ) := by
  ext ⟨k,a⟩ e
  cases e
  by_cases hr : a.1.val = 0
  · have h₀ := shock_zero (ξ := ξ) hF k (Report.table a) hr
    simp [Lift.pulse,Lift.pile,Lift.cellRows,h₀]
  · let _ : NeZero a.1.val := ⟨hr⟩
    simp only [Lift.pulse,Lift.pile,Lift.cellRows,of_apply,labelWeight,trim_mark]

omit [Fintype V] [DecidableEq V] in
theorem raw_le (B : One.Column S V) (ξ : Record K) (k : Fin K) (x : Entry V) :
    |B.rawGlow ξ k x ()| ≤ 2 * |B.observed ξ k x ()| := by
  by_cases h : k.val < S.time ξ
  · have h₁ := pow_le_pow_left₀ (abs_nonneg _) (S.small ξ k h) 2
    rw [sq_abs] at h₁
    have h₂ : 0 < 1 - T.drift k ξ ^ 2 := by linarith
    have h₃ : 1 ≤ 2 * |S.chance.noise k.val ξ| := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow,sq_abs]
      linarith [S.chance.is_noise.lower _ k.isLt ξ]
    rw [One.Column.rawGlow,One.Column.observed,One.Column.shock,One.Column.glow,Low.upTo_of_lt h,
      Low.upTo_of_lt h,Walk.glow_blank,abs_mul,abs_div,abs_of_pos h₂,← mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left (div_nonneg (abs_nonneg _) h₂.le) h₃)
    exact le_div_self (abs_nonneg _) h₂ (sub_le_self _ (sq_nonneg _))
  · rw [One.Column.rawGlow,Low.upTo_of_ge h,abs_zero]
    positivity

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
