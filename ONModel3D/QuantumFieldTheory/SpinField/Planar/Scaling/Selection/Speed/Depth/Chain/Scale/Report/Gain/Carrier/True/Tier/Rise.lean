module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Quadrant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One stair. The corner combinations of the coarser letter exceed those
of the finer letter by a slim vector, the exchange of one letter in the
whole lattice, up to a constant and unit shift differences of slim
vectors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor)
open Recovery.Layer.Band (domain)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open UniqueCFT.Report (Law)
open Real (exp)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

theorem exch_stable {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k →
      ∃ c > (0:ℝ), ∃ C₁ > (0:ℝ), ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ {F C B : Type} [Fintype F] [Fintype C] [Fintype B] [Nonempty F] [Nonempty C] [Nonempty B]
        [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
        [MeasurableSpace B] [MeasurableSingletonClass B] {L : ℕ} {p : Letters B}
        {P : Sensor F 0 L} {K : F → Law C} {O : Sensor B 0 L} {J : F × C → B → ℝ} {δ : ℝ}
        (s : Stair ν p P K O J κ δ), δ ≤ δ₀ →
        Stable s.report.entries_pos (2*k) c C₁ d D (exch s) := by
  obtain ⟨δ₁,hδ₁,h₁⟩ := exch_near hν
  obtain ⟨δ₂,hδ₂,h₂⟩ := exch_slim hν
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun κ hκ hκ' k hk => ?_⟩
  have hk' : 1 ≤ 2*k := by omega
  obtain ⟨c,hc,C₁,hC₁,h₁⟩ := h₁ κ hκ hκ' (2*k) hk'
  obtain ⟨d,hd,D,hD,h₂⟩ := h₂ κ hκ hκ' k hk
  refine ⟨c,hc,C₁+2*D*exp (c*16),by positivity,d,hd,D,hD,?_⟩
  intro F C B _ _ _ _ _ _ _ _ _ _ _ _ L p P K O J δ s hδ
  have hs (U : Finset Site) := h₂ s (hδ.trans (min_le_right _ _)) U
  refine ⟨hs,fun U U' n hU h₀ => ?_,fun U h₀ => ite_eq_right h₀⟩
  have hbig : lpNorm (exch s U - exch s U' : Hilbert p) (2*k : ℕ) p.toMeasure ≤ 2*D := by
    have h := (lp_add hk' (hs U).whole (lp_neg (hs U').whole)).2
    rw [← sub_eq_add_neg] at h
    exact h.trans_eq (two_mul D).symm
  by_cases h₃ : (0:Site) ∈ U
  · by_cases hn : 16 ≤ n
    · refine (h₁ s (hδ.trans (min_le_left _ _)) U U' n hn hU h₃ (h₀.mp h₃)).2.trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le
    · refine hbig.trans ?_
      have h₄ : 1 ≤ exp (c*16)*exp (-(c*n)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : (n:ℝ) ≤ 16 := by exact_mod_cast (not_le.mp hn).le
        nlinarith only [this,hc]
      have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2*D)
      have h₆ : 0 ≤ C₁*exp (-(c*n)) := by positivity
      linarith only [h₅,h₆]
  · rw [show exch s U = 0 from ite_eq_right h₃,show exch s U' = 0 from ite_eq_right (mt h₀.mpr h₃),sub_self]
    exact (Slim.zero (hp := s.report.entries_pos) (d := d)).whole.2.trans (by positivity)

/-- The cost of one stair. -/
theorem rise {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ {F C B : Type} [Fintype F] [Fintype C] [Fintype B] [Nonempty F] [Nonempty C] [Nonempty B]
        [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
        [MeasurableSpace B] [MeasurableSingletonClass B] {L : ℕ} {p : Letters B}
        {P : Sensor F 0 L} {K : F → Law C} {O : Sensor B 0 L} {J : F × C → B → ℝ} {δ : ℝ}
        (s : Stair ν p P K O J κ δ) (hh : Homogeneous p), δ ≤ δ₀ → ∃ Z V : Hilbert p,
        Slim s.report.entries_pos (2*k) d D Z ∧
        (∀ N : ℕ, MemLp (Z - exch s (box N) : Hilbert p) (2*k : ℕ) p.toMeasure ∧
          lpNorm (Z - exch s (box N) : Hilbert p) (2*k : ℕ) p.toMeasure ≤ D*exp (-(d*N))) ∧
        Glides hh s.report.entries_pos (2*k) d D V ∧
        Tendsto (fun R => s.report.vector (drop (duo P K) O J (R+1+R) (gap P (coarse P K) R))) atTop
          (𝓝 (Z+V)) := by
  obtain ⟨δ₀,hδ₀,h₁⟩ := exch_stable hν
  refine ⟨δ₀,hδ₀,fun κ hκ hκ' k hk => ?_⟩
  obtain ⟨c,hc,C₁,hC₁,d,hd,D,hD,h₁⟩ := h₁ κ hκ hκ' k hk
  obtain ⟨d',hd',D',hD',h₂⟩ := corner_limit hc hC₁ hd hD.le
  let e := min c (min d d')
  have he : 0 < e := lt_min hc (lt_min hd hd')
  let M := max C₁ (max D D')
  have hM : 0 < M := lt_max_of_lt_left hC₁
  refine ⟨e,he,M,hM,?_⟩
  intro F C B _ _ _ _ _ _ _ _ _ _ _ _ L p P K O J δ s hh hδ
  have hs := h₁ s hδ
  have hk' : 2 ≤ 2*k := by omega
  obtain ⟨Z,hZ,hZs,hZN⟩ := hs.whole hk' hc hC₁.le
  obtain ⟨V,hV,ht⟩ := h₂ hh hk' hs Z hZ
  refine ⟨Z,coin F C • (Hilbert.tests p).one + ∑ j, (translate hh (Pi.single j 1) (V j) - V j),
    hZs.mono ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_right _ _)),
    fun N => ⟨(hZN N).1,(hZN N).2.trans ?_⟩,⟨_,V,fun j => (hV j).mono ((min_le_right _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)),rfl⟩,?_⟩
  · refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le hM.le
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)
  · have h := ht.add_const (coin F C • (Hilbert.tests p).one)
    rw [add_assoc,add_comm (∑ j, _) (coin F C • _)] at h
    exact h.congr fun R => (gap_vector hν s hh R).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
