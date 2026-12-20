module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.TorusMode
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Squared trigonometric polynomials test the order of two finite
measures. Approximate the indicator of a measurable set in L² of the
sum measure, so both integrals converge along the same approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory UnitAddTorus
open scoped ENNReal InnerProductSpace

variable {d : Type} [Fintype d]

def modeSpan (d : Type) [Fintype d] : Submodule ℂ C(UnitAddTorus d,ℂ) :=
  Submodule.span ℂ (Set.range mFourier)

private def restrictL2 {α : Type} [MeasurableSpace α] {μ ρ : Measure α} (h : μ ≤ ρ) :
    Lp ℂ 2 ρ →L[ℝ] Lp ℂ 2 μ :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
    (show μ ≤ (1:ℝ≥0∞) • ρ by simpa only [one_smul] using h)

private theorem restrictL2_norm {α : Type} [MeasurableSpace α] {μ ρ : Measure α}
    (h : μ ≤ ρ) (u : Lp ℂ 2 ρ) {f : α → ℂ} (he : u =ᵐ[ρ] f) :
    ‖restrictL2 h u‖^2 = ∫ p, ‖f p‖^2 ∂μ := by
  have he' : restrictL2 h u =ᵐ[μ] f := by
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (show μ ≤ (1:ℝ≥0∞) • ρ by simpa only [one_smul] using h) u).trans
        ((Measure.absolutelyContinuous_of_le h).ae_eq he)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he'] with p hp
  rw [hp,real_inner_self_eq_norm_sq]

theorem measure_le_of_mode_squares {μ ρ : Measure (UnitAddTorus d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (ht : ∀ P ∈ modeSpan d, (∫ p, ‖P p‖^2 ∂μ) ≤ ∫ p, ‖P p‖^2 ∂ρ) : μ ≤ ρ := by
  let m := μ + ρ
  have h1 : μ ≤ m := Measure.le_add_right le_rfl
  have h2 : ρ ≤ m := Measure.le_add_left le_rfl
  have hnorm (u : Lp ℂ 2 m) : ‖restrictL2 h1 u‖^2 ≤ ‖restrictL2 h2 u‖^2 := by
    have hd := (ContinuousMap.toLp_denseRange ℂ m ℝ (p := 2) (by norm_num)).dense_image
      (ContinuousMap.toLp 2 m ℝ).continuous (mode_dense d)
    refine hd.induction ?_ (isClosed_le ((restrictL2 h1).continuous.norm.pow 2)
      ((restrictL2 h2).continuous.norm.pow 2)) u
    rintro _ ⟨P,hP,rfl⟩
    rw [restrictL2_norm h1 _ (ContinuousMap.coeFn_toLp m P),
      restrictL2_norm h2 _ (ContinuousMap.coeFn_toLp m P)]
    exact ht P hP
  refine Measure.le_iff.mpr fun A hA => ?_
  let f := A.indicator (fun _ => (1:ℂ))
  have hf : MemLp f 2 m := (memLp_const _).indicator hA.nullMeasurableSet
  have hh := hnorm (hf.toLp f)
  rw [restrictL2_norm h1 _ hf.coeFn_toLp, restrictL2_norm h2 _ hf.coeFn_toLp] at hh
  have he (p) : ‖f p‖^2 = A.indicator (fun _ => (1:ℝ)) p := by
    by_cases hp : p ∈ A <;> simp [f,hp]
  simp only [he,integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one,Measure.real_def] at hh
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ A) (measure_ne_top ρ A)).mp hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
