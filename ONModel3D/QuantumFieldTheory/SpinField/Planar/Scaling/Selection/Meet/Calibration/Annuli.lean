module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Fourth

/-! Integrability at arbitrary annulus depths and joint control
from separate moments of the true point representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open Marker MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype I] {e U : I → ℕ → Ω → ℝ} {A C ρ : ℝ}

theorem Single.integrable (h : Single μ U)
    (he : ∀ i j, Measurable (e i j))
    (hp : ∀ i j, ∀ᵐ x ∂μ, e i j x ∈ Set.Icc (0:ℝ) 1)
    (S : Finset I) (m : I → ℕ) : Integrable (weight e U S m) μ := by
  obtain ⟨_,_,hD⟩ := h.fourth S
  let p (x : Ω) := (∏ i ∈ S, U i (m i) x)^2
  have hm : Measurable p := (Finset.measurable_prod S
    (f := fun i => U i (m i)) (fun _ _ => h.measured _ _)).pow_const _
  have hi : MemLp p 2 μ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (hD m).1
  have hv : Measurable (portions e m) := by
    apply Finset.measurable_prod
    intro i _
    exact Finset.measurable_prod _ (fun j _ => he i j)
  have ha : ∀ᵐ x ∂μ, ∀ i, ∀ j ∈ range (m i), e i j x ∈ Set.Icc (0:ℝ) 1 :=
    eventually_all.mpr fun i => (eventually_all_finset _).mpr fun j _ => hp i j
  have hz : MemLp (portions e m) 2 μ := by
    apply MemLp.of_bound hv.aestronglyMeasurable 1
    filter_upwards [ha] with x hx
    have hn : ∀ i, ∀ j ∈ range (m i), 0 ≤ e i j x := fun i j hj => (hx i j hj).1
    have hs : ∀ i, 0 ≤ ∏ j ∈ range (m i), e i j x := fun i => prod_nonneg (hn i)
    rw [Real.norm_of_nonneg (show 0 ≤ portions e m x from prod_nonneg fun i _ => hs i)]
    exact prod_le_one₀ (fun i _ => hs i) fun i _ =>
      prod_le_one₀ (hn i) fun j hj => (hx i j hj).2
  exact hz.integrable_mul hi

/-- Mismatch and conditional transport on the nested annuli. No
product moments are assumed for the point representatives. -/
structure Annuli (μ : Measure Ω) (e U : I → ℕ → Ω → ℝ) (A C ρ : ℝ) : Prop where
  cost : 0 ≤ A
  cap : 0 ≤ C
  rate : 0 ≤ ρ
  unit : ρ ≤ 1
  small : A * ρ < 1
  measured : ∀ i j, Measurable (e i j)
  positive : ∀ i j, ∀ᵐ x ∂μ, e i j x ∈ Set.Icc (0:ℝ) 1
  joint : ∀ m, (∫ x, portions e m x ∂μ) ≤ (ρ ^ (∑ j, m j)) ^ 2
  single : Single μ U
  annulus : ∀ S i, i ∉ S → ∀ m, (∀ᵐ x ∂μ, U i (m i) x ^ 2 ≤ C) ∨
    Annulus μ (weight e U S m) (U i (m i)) (U i (m i+1)) (e i (m i)) A C

theorem Annuli.family (h : Annuli μ e U A C ρ) : PointFamily μ e U A C ρ :=
  ⟨h.cost, h.cap, h.rate, h.unit, h.small, h.positive, h.joint,
    h.single.integrable h.measured h.positive, h.single.fourth, h.annulus⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
