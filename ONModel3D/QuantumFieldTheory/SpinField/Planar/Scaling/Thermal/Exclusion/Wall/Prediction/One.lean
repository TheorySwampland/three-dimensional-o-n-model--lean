module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall

/-! Only one thermal bond at a time needs preparation in prediction.
The pointwise bound of an approximant may grow without restriction
as the accuracy improves. Its prediction bound stays uniform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open Filter MeasureTheory
open Stress.Fixed (prediction IsBoundedObservable abs_prediction_add_sub_le)
open Stress.Fixed.Construction (freeCube prediction_le_integral)

variable {ι : Type*} {l : Filter ι} {T : ℕ → ℝ} {n : ι → ℕ} {F : Probe}
  {r : ℕ} {D M η ρ : ℝ}

/-- Approximation by a bounded observable on the same small cube. -/
def Approx (F : Probe) (r : ℕ) (η D : ℝ) : Prop :=
  ∃ G : Probe, Measurable G ∧ DependsOn G (box r : Set Site) ∧
    (∀ σ, |G σ| ≤ D) ∧ prediction (F - G) r ≤ η

/-- Fixed positive physical radii and the three positive directions.
No estimate involves two different thermal bonds. -/
def One (l : Filter ι) (T : ℕ → ℝ) (n : ι → ℕ) : Prop :=
  ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ᶠ i in l,
    ∀ j : Fin 3, Approx (bond T (n i) j) ⌊ρ * (n i : ℝ)⌋₊ η D

private theorem close_prediction (hF : IsBoundedObservable F) {G : Probe}
    (hG : IsBoundedObservable G) (he : prediction (F - G) r ≤ η) :
    |prediction F r - prediction G r| ≤ η := by
  have h := abs_prediction_add_sub_le hG.1 (hF.sub hG) r
  rw [add_comm G, sub_add_cancel] at h
  exact h.trans he

theorem Approx.bound (h : Approx F r η D) (hr : 0 < r) (hf : IsBoundedObservable F) :
    prediction F r ≤ D + η := by
  obtain ⟨G,hg,_,hb,he⟩ := h
  have hG : IsBoundedObservable G := ⟨hg,D,hb⟩
  have h₁ := (abs_le.mp (close_prediction hf hG he)).2
  have h₂ := prediction_le_integral hr hg (hG.integrable _)
  have h₃ : (∫ σ, |G σ| ∂(freeCube r).toMeasure) ≤ D := by
    simpa using integral_mono (hG.integrable _).abs (integrable_const _) hb
  linarith only [h₁, h₂, h₃]

theorem Approx.change (h : Approx F r η D) (hf : Local F r M) (hη : η ≤ 1) :
    ∃ G, Change F G r (M + 1) η D := by
  obtain ⟨G,hg,hd,hb,he⟩ := h
  have hG : IsBoundedObservable G := ⟨hg,D,hb⟩
  have hl := (abs_le.mp (close_prediction hf.bounded hG he)).1
  refine ⟨G, ⟨hf.bounded,hf.depends,hf.predict.trans (le_add_of_nonneg_right zero_le_one)⟩,
    ⟨hG,hd,?_⟩, ⟨hf.bounded.sub hG,?_,he⟩, hb⟩
  · linarith only [hl, hη, hf.predict]
  · exact fun _ _ h => congrArg₂ (· - ·) (hf.depends h) (hd h)

/-- First take an approximation at accuracy one to fix the common
prediction bound. Finer approximations do not change that bound. -/
theorem One.bounds (h : One l T n) (hn : Tendsto n l atTop) (hρ : 0 < ρ) (M₀ : ℝ) :
    ∃ M ≥ max M₀ 1, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∃ D ≥ (0 : ℝ), ∀ᶠ i in l,
      ∀ j : Fin 3, ∃ G, Change (bond T (n i) j) G ⌊ρ * (n i : ℝ)⌋₊ M η D := by
  obtain ⟨H,hH,hb⟩ := h ρ hρ 1 zero_lt_one
  let M := max M₀ (H + 1)
  refine ⟨M + 1, max_le ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) ?_,
    fun η hη => ?_⟩
  · exact le_add_of_nonneg_left (le_trans (by positivity : 0 ≤ H + 1) (le_max_right _ _))
  obtain ⟨D,hD,hd⟩ := h ρ hρ η hη.1
  refine ⟨D,hD,?_⟩
  have hs := ((tendsto_nat_floor_mul_atTop _ hρ).comp hn).eventually (eventually_gt_atTop 0)
  filter_upwards [hb, hd, hs] with i hi hu hr j
  have hf : IsBoundedObservable (bond T (n i) j) :=
    IsBoundedObservable.of_continuous (Thermal.Dose.Forest.continuous_thermal ..)
  exact (hu j).change (bond_local _ _ _ hr ((hi j).bound hr hf |>.trans (le_max_right _ _))) hη.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
