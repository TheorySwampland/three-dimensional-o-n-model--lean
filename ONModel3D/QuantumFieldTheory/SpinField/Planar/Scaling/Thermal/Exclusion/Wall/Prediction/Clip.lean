module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.One
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Clip

/-! A fixed-accuracy magnetic preparation only needs a second moment
on its own free cube. Pointwise clipping turns it into a bounded local
approximation at a cost independent of the lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open Filter MeasureTheory
open Stress.Fixed (IsBoundedObservable prediction prediction_add_le)
open Stress.Fixed.Construction (freeCube prediction_le_integral)
open Stress.Fixed.Construction.Trim (clip clip_bound bounded_clip clip_error excess)

variable {ι : Type*} {l : Filter ι} {T : ℕ → ℝ} {n : ι → ℕ}
  {r : ℕ} {F G : Probe} {D η L : ℝ}

private theorem tail (hL : 0 < L) (x : ℝ) : |x - clip L x| ≤ x^2 / L := by
  rw [clip_error hL.le, excess, le_div_iff₀ hL]
  by_cases h : L < |x|
  · rw [ite_eq_left h, mul_one, mul_one]
    nlinarith only [sq_abs x, sq_nonneg L, mul_le_mul_of_nonneg_left h.le (abs_nonneg x)]
  · rw [ite_eq_right h, mul_zero, mul_zero, sub_zero, zero_mul]
    exact sq_nonneg x

theorem clip_approx (hr : 0 < r) (hf : IsBoundedObservable F)
    (hg : IsBoundedObservable G) (hd : DependsOn G (box r : Set Site))
    (he : prediction (F - G) r ≤ η) (hL : 0 < L)
    (hs : (∫ σ, G σ ^ 2 ∂(freeCube r).toMeasure) ≤ D) :
    Approx F r (η + D / L) L := by
  let Y : Probe := fun σ => clip L (G σ)
  have hy : IsBoundedObservable Y := bounded_clip hL.le hg.1
  refine ⟨Y,hy.1,fun _ _ h => congrArg (clip L) (hd h),fun _ => clip_bound hL.le _,?_⟩
  have h := prediction_add_le (hf.sub hg) (hg.sub hy) r
  rw [sub_add_sub_cancel] at h
  refine h.trans (add_le_add he ?_)
  have hi := (hg.sub hy).integrable (freeCube r)
  have hsq : Integrable (fun σ => G σ ^ 2) (freeCube r).toMeasure := by
    simpa only [sq] using (hg.mul hg).integrable (freeCube r)
  refine (prediction_le_integral hr (hg.sub hy).1 hi).trans ?_
  refine (integral_mono hi.abs (hsq.div_const L) (fun σ => tail hL (G σ))).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hs hL.le

/-- Magnetic test pairs, or any local approximants with the same
second moment estimate, may be used in the three directions. -/
def Square (l : Filter ι) (T : ℕ → ℝ) (n : ι → ℕ) : Prop :=
  ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ᶠ i in l, ∀ j : Fin 3,
    let r := ⌊ρ * (n i : ℝ)⌋₊
    ∃ G : Probe, IsBoundedObservable G ∧ DependsOn G (box r : Set Site) ∧
      (∫ σ, G σ ^ 2 ∂(freeCube r).toMeasure) ≤ D ∧ prediction (bond T (n i) j - G) r ≤ η

theorem Square.one (h : Square l T n) (hn : Tendsto n l atTop) : One l T n := by
  intro ρ hρ η hη
  obtain ⟨D,hD,hd⟩ := h ρ hρ _ (half_pos hη)
  let L := (1 + D) / (η/2)
  have hL : 0 < L := by unfold L; positivity
  have he : η/2 + D/L ≤ η := by
    have hl : D / L ≤ η/2 := (div_le_iff₀' hL).mpr (by
      unfold L
      rw [div_mul_cancel₀ _ (half_pos hη).ne']
      linarith)
    exact (add_le_add le_rfl hl).trans_eq (add_halves _)
  refine ⟨L,hL.le,?_⟩
  filter_upwards [hd, ((tendsto_nat_floor_mul_atTop _ hρ).comp hn).eventually
    (eventually_gt_atTop 0)] with i hi hr j
  obtain ⟨G,hg,hs,hu,hv⟩ := hi j
  have hf : IsBoundedObservable (bond T (n i) j) :=
    IsBoundedObservable.of_continuous (Thermal.Dose.Forest.continuous_thermal ..)
  obtain ⟨Y,hy,hY,hb,he'⟩ := clip_approx hr hf hg hs hv hL hu
  exact ⟨Y,hy,hY,hb,he'.trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
