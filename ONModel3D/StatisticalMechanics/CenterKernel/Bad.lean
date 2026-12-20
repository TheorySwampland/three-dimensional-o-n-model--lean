module

public import ONModel3D.StatisticalMechanics.CenterKernel.Oscillation
public import ONModel3D.StatisticalMechanics.CenterKernel.Defect
import Mathlib.Tactic.Ring

/-! Control of the exceptional oscillation event for either side of a plan,
center-kernel/rigid.md, lines 85–90 and center-kernel/latent.md, line 63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison

open MeasureTheory

variable {N : ℕ+} (c : Comparison N) {a b : ℕ}

def bad (a b : ℕ) (δ : ℝ) (σ : SpinConfiguration N) : Prop :=
  ∃ j ∈ Finset.Icc a b, δ^2/4 ≤ |c.posterior j σ - c.posterior a σ|

theorem measurableSet_bad (hβ : 0 ≤ c.β) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b+1 ≤ c.L) (δ : ℝ) : MeasurableSet {σ | c.bad a b δ σ} := by
  have he : {σ | c.bad a b δ σ} =
      ⋃ j ∈ Finset.Icc a b, {σ | δ^2/4 ≤ |c.posterior j σ - c.posterior a σ|} := by
    ext σ
    simp [bad]
  rw [he]
  refine Finset.measurableSet_biUnion _ fun j hj => ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
  exact measurableSet_le measurable_const
    (((c.valid hβ (ha.trans h₁) (by omega)).continuous.sub
      (c.valid hβ ha (by omega)).continuous).abs.measurable)

theorem depends_bad (ha : 1 ≤ a) (hab : a ≤ b) (hb : b+1 ≤ c.L) (δ : ℝ) :
    DependsOn (c.bad a b δ) (c.band a b : Set Site) := by
  intro σ τ he
  have hp {j} (h₁ : a ≤ j) (h₂ : j ≤ b) : c.posterior j σ = c.posterior j τ :=
    c.depends (ha.trans h₁) (by omega) fun x hx => he x (c.layer_sub_band h₁ h₂ hx)
  apply propext
  refine exists_congr fun j => and_congr_right fun hj => ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
  rw [hp h₁ h₂, hp le_rfl hab]

theorem bad_le (hβ : 0 ≤ c.β) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b+1 ≤ c.L)
    {δ : ℝ} (hd : 0 < δ) (hs : c.value b - c.value a ≤ δ^6/64)
    {π : ProbabilityMeasure (Pattern N (c.band a b) × Pattern N (c.band a b))}
    (hπ : Plan (c.band a b) c.left c.right π) :
    π.toMeasure.real {z | c.bad a b δ (fillRegion (c.band a b) c.ω z.1) ∨
      c.bad a b δ (fillRegion (c.band a b) c.ω z.2)} ≤ δ^2/4 := by
  refine (hπ.bad c.ω (c.measurableSet_bad hβ ha hab hb δ) (c.depends_bad ha hab hb δ)).trans ?_
  have hu : 0 < δ^2/4 := by positivity
  refine le_of_mul_le_mul_left ?_ (pow_pos hu 2)
  exact ((c.oscillation hβ ha hab hb hu).trans hs).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison
end
end
