module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Trim.Charge

/-! Use one family of parallel mirrors. The initial prediction is
controlled by the positive preparation before any wall insertions.
The spectator cost is the same exterior cut as in the annulus bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical.Cut (box_subset)
open Stress.Fixed (prediction IsBoundedObservable)
open Stress.Fixed.Construction (prediction_le_integral freeCube)
open Stress.Fixed.Shell (mirror)
open Delete.Source (free)
open Wall (Observable Pair rim vacuum)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)

variable {p : Pair} {r s : ℕ} {α d M U c : ℝ}

theorem initial (hr : 1 ≤ r) (ha : neighborhood p.A ⊆ box r)
    (f : Observable) (hf : Test (rim p.A : Set Site) f) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    prediction (remainder p f c) r ≤ 2 * ∫ σ, p.X σ ∂free (4*r) := by
  have hi (F : Observable) : Integrable F (free (4*r)) := by
    unfold free
    exact F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : (∫ σ, p.X σ ∂free (4*r)) = ∫ σ, p.front σ ∂free (4*r) :=
    integral_resample_of_interior betaChi (ha.trans (box_subset (by omega)))
      0 (Stress.Fixed.exterior 0) p.X
  let F := remainder p f c
  refine (prediction_le_integral hr F.continuous.measurable (hi F)).trans ?_
  rw [two_mul]
  conv_rhs =>
    lhs
    rw [he]
  rw [← integral_add (hi p.front) (hi p.X)]
  refine integral_mono (hi F).abs ((hi p.front).add (hi p.X)) fun σ => ?_
  change |p.front σ * f σ - c * p.X σ| ≤ p.front σ + p.X σ
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg (p.front_nonneg σ) (hf.mem σ).1),
    abs_of_nonneg (mul_nonneg hc.1 (p.near_nonneg σ))]
  exact add_le_add (mul_le_of_le_one_right (p.front_nonneg σ) (hf.mem σ).2)
    (mul_le_of_le_one_left (p.near_nonneg σ) hc.2)

/-- One-mirror decay on the entire range of distances. The test,
coefficient and scale normalization are all allowed to vary. -/
def Mirror (p : Pair) (r s : ℕ) (α d M : ℝ) : Prop :=
  ∃ U ≥ (0:ℝ), (∫ σ, p.X σ ∂free (4*r)) ≤ U ∧
    U * price p s ≤ M * ((s:ℝ)/r)^d ∧
    ∀ f : Observable, Test (rim p.A : Set Site) f →
      ∃ c ∈ Set.Icc (0:ℝ) 1, ∀ h : ℕ, 2*r ≤ h → h ≤ s →
        (h:ℝ)^α * mirror (XY.freeState betaChi) (remainder p f c) h ≤ (r:ℝ)^α * U

theorem mirror_of_cost (h : Trim.cost p r s ≤ M * ((s:ℝ)/r)^d)
    (hm : ∀ f : Observable, Test (rim p.A : Set Site) f →
      ∃ c ∈ Set.Icc (0:ℝ) 1, ∀ h : ℕ, 2*r ≤ h → h ≤ s →
        (h:ℝ)^α * mirror (XY.freeState betaChi) (remainder p f c) h ≤
          (r:ℝ)^α * ∫ σ, p.X σ ∂free (4*r)) :
    Mirror p r s α d M :=
  ⟨_,integral_nonneg p.near_nonneg,le_rfl,h,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
