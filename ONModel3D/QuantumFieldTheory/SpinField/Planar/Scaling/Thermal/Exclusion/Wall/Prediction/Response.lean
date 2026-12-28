module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Test

/-! Uniform absolute continuity of one signed response, evaluated on
one layer of the original lattice in a free fourfold cube. This is
equivalent to bounded-accuracy preparation of the normalized bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open MeasureTheory Filter

variable {ι : Type*} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {n : ι → ℕ}

def Response (l : Filter ι) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ι → ℕ) : Prop :=
  ∀ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ i in l,
    Rare ⌊ρ * (n i : ℝ)⌋₊ (normalized ν (n i)) ε δ

theorem response_iff (hn : Tendsto n l atTop) : Response l ν n ↔ Axis l ν n := by
  rw [axis_iff hn]
  constructor
  · intro h ρ hρ ε hε
    obtain ⟨δ,hδ,hd⟩ := h ρ hρ ε hε
    refine ⟨ε/δ,by positivity,?_⟩
    filter_upwards [hd, ((tendsto_nat_floor_mul_atTop _ hρ).comp hn).eventually
      (eventually_gt_atTop 0)] with i hi hr
    exact hi.excess_le hr (normalized_bounded ν _) (normalized_local ν _ hr) hε hδ
  · intro h ρ hρ ε hε
    obtain ⟨D,hD,hd⟩ := h ρ hρ _ (half_pos hε)
    let δ := (ε/2)/(1+D)
    have hδ : 0 < δ := by unfold δ; positivity
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hd, ((tendsto_nat_floor_mul_atTop _ hρ).comp hn).eventually
      (eventually_gt_atTop 0)] with i hi hr
    intro H hH hs
    have he := (excess_iff hr (normalized_bounded ν _) (normalized_local ν _ hr) hD).mp hi H hH
    have hle : D * δ ≤ ε/2 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le).trans_eq
        (mul_div_cancel₀ _ (by positivity : (1 : ℝ) + D ≠ 0))
    exact he.trans ((add_le_add le_rfl ((mul_le_mul_of_nonneg_left hs hD).trans hle)).trans_eq
      (add_halves _))

theorem Response.one (h : Response l ν n) (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (hn : Tendsto n l atTop) : One l (Unit.T ν) n :=
  ((response_iff hn).mp h).one hν hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
