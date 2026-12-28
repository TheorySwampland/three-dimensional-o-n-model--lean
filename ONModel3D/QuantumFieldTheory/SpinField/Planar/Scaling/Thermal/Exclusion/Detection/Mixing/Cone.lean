module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Resolution

/-! Positivity of mixed lattice readings determines the order at
the first reflection plane. A norm-dense set of nonnegative test
vectors suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Selection.Threshold
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell (flip_bounded)
open NonGaussian (betaChi)
open Wall (Observable vacuum)
open scoped Topology InnerProductSpace

variable {ι : Type*} {l : Filter ι} {X W : ι → Observable} {r : ι → ℕ}
    {P : Fiber} {χ : P.Charge} {x w : P.E}

def visible (P : Fiber) (l : Filter ι) (X W : ι → Observable) (r : ι → ℕ)
    (x w : P.E) : Set P.E :=
  {z | ∃ Y : ι → Observable, (∀ᶠ i in l, ∀ σ, 0 ≤ Y i σ) ∧
    Tendsto (fun i => reflection (X i) (Y i) (r i)) l (𝓝 ⟪x,z⟫_ℝ) ∧
    Tendsto (fun i => reflection (W i) (Y i) (r i)) l (𝓝 ⟪w,z⟫_ℝ)}

theorem reflection_mono {F G H : Observable} (h : ℕ)
    (hF : ∀ σ, F σ ≤ G σ) (hH : ∀ σ, 0 ≤ H σ) :
    reflection F H h ≤ reflection G H h := by
  have hi (A : Observable) : IsBoundedObservable A := .of_continuous A.continuous
  exact integral_mono (((hi F).mul (flip_bounded (hi H) _ _)).integrable _)
    (((hi G).mul (flip_bounded (hi H) _ _)).integrable _)
    (fun σ => mul_le_mul_of_nonneg_right (hF σ) (hH _))

theorem cone [l.NeBot] (ho : Order P χ)
    (hv : P.positive ⊆ closure (visible P l X W r x w))
    (hw : ∀ i σ, 0 ≤ W i σ) (hx : ∀ i σ, W i σ ≤ X i σ) :
    w ∈ P.positive ∧ x - w ∈ P.positive := by
  let S : Set P.E := {z | 0 ≤ ⟪w,z⟫_ℝ ∧ ⟪w,z⟫_ℝ ≤ ⟪x,z⟫_ℝ}
  have hk (v : P.E) : Continuous (fun z : P.E => ⟪v,z⟫_ℝ) :=
    continuous_const.inner continuous_id
  have hS : IsClosed S := (isClosed_le (continuous_const (y := (0:ℝ))) (hk w)).inter
    (isClosed_le (hk w) (hk x))
  have hi : visible P l X W r x w ⊆ S := by
    rintro z ⟨Y,hY,h₁,h₂⟩
    constructor
    · refine ge_of_tendsto h₂ ?_
      filter_upwards [hY] with i hy
      exact integral_nonneg fun σ => mul_nonneg (hw i σ) (hy _)
    · refine le_of_tendsto_of_tendsto h₂ h₁ ?_
      filter_upwards [hY] with i hy
      exact reflection_mono _ (hx i) hy
  have he := hv.trans (closure_minimal hi hS)
  refine ⟨(ho.dual _).mpr fun _ hz => (he hz).1,(ho.dual _).mpr fun z hz => ?_⟩
  rw [inner_sub_left]
  exact sub_nonneg.mpr (he hz).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
