module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Join.Project
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection.Result

/-! Simultaneous choices of scales, degree, and moment parameters for the mixed estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Terminal Filter

variable {N : ℕ+} {β A C e : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Choose the width exponent before choosing the degree of the polynomial
projection. The same choice pays for the covariance sum and the mirror. -/
theorem precision (hA : 10 ≤ A) (hC : 1 ≤ C) (he : 0 < e) :
    ∃ ε > (0:ℝ), 2*ε ≤ e ∧ ε ≤ 1 ∧ (A+2)*ε ≤ 1/3 ∧
    ∀ η ≤ ε, extra A C * (ε+η) ≤ 0.01 ∧ (A+2)*(3*ε+4*η) ≤ 0.01 := by
  have ha : 0 < A+2 := by linarith
  have hu : 0 < extra A C := by unfold extra; positivity
  let ε := min (e/2) (min 1 (0.001/extra A C))
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : extra A C * ε ≤ 0.001 := (le_div_iff₀' hu).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have h₂ : (A+2)*ε ≤ 0.001 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha.le hC) hε.le).trans h₁
  refine ⟨ε, hε, by linarith [show ε ≤ e/2 from min_le_left _ _],
    (min_le_right _ _).trans (min_le_left _ _), by linarith, fun η hη => ?_⟩
  constructor
  · linarith [mul_le_mul_of_nonneg_left hη hu.le]
  · linarith [mul_le_mul_of_nonneg_left hη ha.le]

/-- Choice of a frame and all thresholds. The exceptional probability power
and the record constant enter only after the frequency inputs have been fixed. -/
theorem prepared (h : Setting β ν i j) (hf : FineCoarse i j ν) (hz : FineZero i j ν)
    (hl : FineLayer i j ν) (hm : MirrorMoment i j ν) :
    ∃ A₀ ≥ (10:ℝ), ∀ A ≥ A₀, ∀ e > (0:ℝ),
      ∃ ε > (0:ℝ), 2*ε ≤ e ∧ ∃ k ≥ 1, ∃ b ≥ (1:ℝ), Resolution k b ∧
      ∃ η₁ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ B : ℝ, ∃ C : ℝ,
        Along i j ν η C₀ fun R r => ∀ {p : ℤ} {M : Mesh A R r p ε} (P : Basis M k b),
          Ready i j ν P B C := by
  obtain ⟨A₀, hA₀, C, hC, K, η₀, hη₀, h₀⟩ := frequencies h hm hf hz
  obtain ⟨A₁, _, η₁, hη₁, h₁⟩ := higher h
  refine ⟨max A₀ A₁, hA₀.trans (le_max_left _ _), fun A hA e he => ?_⟩
  have ha := hA₀.trans (le_of_max_le_left hA)
  obtain ⟨ε, hε, he', hε', hε₁, hu⟩ := precision ha hC he
  obtain ⟨k₀, hv⟩ := h₀ A (le_of_max_le_left hA) ε hε hε' hε₁
  obtain ⟨k₁, η₂, hη₂, h₂⟩ := first_uniform h hf hz hl ha hε hε'
  let k := max 1 (max k₀ k₁)
  have hk : 1 ≤ k := le_max_left _ _
  obtain ⟨b, hb, hres, a, hs⟩ := projection k hk K
  let η₃ := min η₀ (min η₁ (min η₂ (min ε (1/20))))
  have hη₃ : 0 < η₃ := by unfold η₃; positivity
  refine ⟨ε, hε, he', k, hk, b, hb, hres, η₃, hη₃, fun η hη hη' C₀ B => ?_⟩
  obtain ⟨hm₀, hm₁, hm₂, hε₂, hη₂₀⟩ := (show η ≤ η₀ ∧ η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ ε ∧
    η ≤ 1/20 by simpa only [η₃, le_min_iff] using hη')
  obtain ⟨hu₁, hu₂⟩ := hu η hε₂
  obtain ⟨δ, hδ, hfq⟩ := hv k (le_max_of_le_right (le_max_left _ _))
    b hb a hs η hη hm₀ hu₁ C₀
  obtain ⟨D, hh⟩ := h₁ A (le_of_max_le_right hA) ε hε₁ η hη hm₁ C₀ b hb
  obtain ⟨F, _, hh₁⟩ := h₂ η hη hm₂ C₀ b k (le_max_of_le_right (le_max_right _ _)) (B+1)
  have hh₂ := second h hη hη₂₀ hu₂ C₀ b
  refine ⟨price (extra A C) F D + 10, (((((average hδ hfq).both hh₁).both hh₂).both hh).both
    (Along.order (ready h B))).mono ?_⟩
  rintro R r ⟨⟨⟨⟨hu, hw⟩, hx⟩, hy⟩, hz⟩ p M P
  exact hz P (hu P) (hw P) (hx P) (hy P)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
