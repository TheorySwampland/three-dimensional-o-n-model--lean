module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Norm

/-! The one-slot thin-layer estimate used at the terminal order of the stopping argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

theorem Basic.mono {A : ℝ} (h : Basic i j ν R w q B) (hB : B ≤ A) :
    Basic i j ν R w q A :=
  fun p x ha hb Z hz he => (h p x ha hb Z hz he).trans hB

/-- The side restriction buys the two powers paid for passing to depth w.
No additional lower bound on the depth ratio is used. -/
theorem fine_layer (h : Setting β ν i j) : Terminal.FineLayer i j ν := by
  refine ⟨1,by norm_num,fun ε hε _ => ?_⟩
  obtain ⟨t,ht⟩ := exists_nat_ge (2/ε)
  have ht' : 2 ≤ ε*(t:ℝ) := (div_le_iff₀' hε).mp ht
  refine ⟨t+1+1,1/10000,by norm_num,fun η hη he C₀ b k hk q hq => ?_⟩
  have hρ₀ : 1 ≤ 1+η := by linarith
  have hρ : 1+η ≤ 1.0001 := by linarith
  obtain ⟨C₁,hc₁,h₁⟩ := basic h hρ₀ hρ C₀ q hq
  obtain ⟨C₂,_,h₂⟩ := basic h hρ₀ hρ C₀ (2*q) (by omega)
  let C := max C₁ C₂
  have hc : 0 < C := hc₁.trans_le (le_max_left _ _)
  let D := max 1 (12*(1+b)*costAt q (t+1)*C)
  have hd : 1 ≤ D := le_max_left _ _
  refine ⟨D,hd,1,1,fun R hR hrec w hw hl _ p o d H hh hw' hv => ?_⟩
  have hs := (scale_pos hw hR).le
  have h₁' : Basic i j ν R w q (C*scale R w) :=
    Basic.mono (h₁ R hR hrec w hw hl) (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  have h₂' : Basic i j ν R w (2*q) (C*scale R w) :=
    Basic.mono (h₂ R hR hrec w hw hl) (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)
  have hr : 1 ≤ (R:ℝ)/w := (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hl)
  refine (save h.state hq hc h₁' h₂' hw hl p ht' hk hh hw' hv).trans ?_
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
    (le_mul_of_one_le_right (zero_le_one.trans hd) (Real.one_le_rpow hr (by positivity))))
      (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
