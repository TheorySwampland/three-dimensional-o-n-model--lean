module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Roof

/-! One deterministic price per segment, after allowing for the choice of a test at either
end. The sum is uniform in the top order and the number of reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open MeasureTheory Finset Endpoint Report
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m r : ℕ} {A s w Y τ γ C c v d e : ℝ} {I : Type} [Fintype I]

variable {P : Protocol ↥(slab s w R) K} {step : ↥(slab s w R) × Fin m ≃ Fin K}
  {𝒯 : Test i j ν R L J A P I}

variable {D δ u κ : ℝ}

def charge (𝒯 : Test i j ν R L J A P I) (d D u : ℝ) (a : Index 𝒯 m) :=
  (a.1.val:ℝ)^d * Joint.roof D a.1.val u

theorem charge_nonneg (hL : 1 ≤ L) (hu : 0 < u) (a : Index 𝒯 m) :
    0 ≤ charge 𝒯 d D u a :=
  mul_nonneg (by positivity) (Joint.roof_pos _ (hL.trans (mem_Icc.mp a.1.property).1) hu).le

theorem charge_le (step : ↥(slab s w R) × Fin m ≃ Fin K)
    (hR : 0 < R) (hA : 0 ≤ A) (hJ : J = lastOrder A R) (hm : 2*J ≤ m)
    (hc : Joint.Cover 𝒯 d e) (hL : 2 ≤ L) (hu : 0 < u) :
    ∑ a : Index 𝒯 m, charge 𝒯 d D u a ≤
      ∑ r ∈ Icc L J, (r:ℝ)^(power A d + d) * Joint.roof D r u := by
  rw [Fintype.sum_sigma,← sum_attach (Icc L J)]
  refine sum_le_sum fun r _ => ?_
  obtain ⟨hl,hr⟩ := mem_Icc.mp r.property
  have h₀ : 0 < r.val := by omega
  have hp := Joint.roof_pos D h₀ hu
  simp only [charge,sum_const,card_univ,nsmul_eq_mul]
  rw [Real.rpow_add (by positivity : 0 < (r.val:ℝ)),mul_assoc]
  exact mul_le_mul_of_nonneg_right (mesh_count step hR hA hJ hm hc (hL.trans hl) hl hr)
    (by positivity)

open Filter

/-- A price for all the terminal projections. -/
def Cheap (L : ℕ) (A d D p : ℝ) : Prop :=
  ∀ J R, ∀ U : Joint.Mark R, ∀ u : ℝ, 0 < u → u ≤ 4 * U.size →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/1000 →
  (∑ r ∈ Icc L J, (r:ℝ)^(power A d + d) * Joint.roof D r u) ≤ p * U.size^(2*δ)

theorem eventually_cheap (hκ : 0 < κ) (A d D : ℝ) (p : ℕ) : ∀ᶠ n : ℕ in atTop,
    Cheap (firstOrder κ n) A d D ((n:ℝ)^(-(p:ℝ))) := by
  filter_upwards [sum_roof hκ (power A d + d) D p] with n hn J R U u hu hu' δ hδ hδ'
  exact hn U u hu hu' δ hδ hδ' J

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
