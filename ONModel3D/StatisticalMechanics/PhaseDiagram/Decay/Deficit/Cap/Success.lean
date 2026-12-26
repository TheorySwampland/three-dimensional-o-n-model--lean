module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Restrict

/-! The estimates of the cap for an arbitrary active subset of one segment. The
polynomial number of pieces has already been paid, so the external piece is constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Report Schatten


namespace Trial

variable {N : ℕ+} {S : Finset Site} {K r : ℕ} (T : Trial N S K r)
    {ξ : Record K} {v b : ℝ}

open scoped Classical in
/-- The two cap estimates, for a single test and the allowed active times. -/
def Success (ξ : Record K) (v : ℝ) : Prop :=
  ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/T.R ≤ u → u ≤ 1 →
    ∀ (act : Fin K → Prop) [DecidablePred act], (∀ l, act l → T.Active ξ l.val) →
      let bound := target r * u ^ (1/1000:ℝ)
      let I := band S t u T.R
      (∃ M, Schatten.norm (7/2) M ^ (1/2 : ℝ) ≤ bound ∧
        ∀ l, act l → Below (T.gramAt l.val ξ (T.row ξ v e I l.val)) M) ∧
      Schatten.norm (7/2) (∑ l : Fin K, if act l ∧ T.Good (l.val+1) ξ then
        gram (fun F => T.P.lossMean T.q T.μ T.g T.G l F ξ)
          (T.row ξ v e I (l.val+1)) else 0) ^ (1/2:ℝ) ≤ bound

theorem success (hb : 0 ≤ b) (hv : 0 ≤ v) (h : T.Combined b ξ)
    (he : 8 * normalize r v * b ≤ target r) : T.Success ξ v := by
  classical
  intro e t u hu hu' act _ ha
  obtain ⟨c,hc,hc',⟨C,_,hC,h₁⟩,h₂⟩ := T.groups hb h hv e t hu hu'
  have hu₀ : 0 < u := lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr T.Rpos)) hu
  have h₃ : 2*c ≤ target r * u ^ (1/1000:ℝ) := by
    calc
      _ ≤ 2 * (normalize r v * b * (4 * u ^ (1/1000:ℝ))) :=
        mul_le_mul_of_nonneg_left hc' zero_le_two
      _ = 8 * normalize r v * b * u ^ (1/1000:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)
  constructor
  · refine ⟨C,?_,fun l hl => h₁ l.val (T.mem_times.mpr ⟨ha l hl,by simp⟩)⟩
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff.mpr ⟨hc,hC⟩).trans (by linarith)
  have h₄ := T.pay (fun k => T.row ξ v e (band S t u T.R) (k+1))
    (fun _ => T.row_tame _ _ _ _ _) h₂ (fun l => act l ∧ T.Good (l.val+1) ξ)
    fun l hl => T.mem_times.mpr ⟨ha l hl.1,fun _ => hl.2⟩
  rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
  exact ⟨by linarith,h₄.trans ((show 2*c^2 ≤ (2*c)^2 by nlinarith [sq_nonneg c]).trans
    (pow_le_pow_left₀ (by positivity) h₃ 2))⟩

/-- The high estimate and the ordinary thresholds are only needed on the times
of the test segment. -/
theorem admissible {a : ℝ} (h : ∀ k, T.start ≤ k → k ≤ T.stop → T.BoundAt k ξ)
    (ho : ∀ k ≤ T.H, T.Ordinary a k ξ) : T.Admissible a ξ := by
  intro k hk l hl he
  have h₁ := he.trans hk.2.1
  exact ⟨hk.2.2 l hl he,h l hl h₁,ho l (h₁.trans (Nat.le_succ _))⟩

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
