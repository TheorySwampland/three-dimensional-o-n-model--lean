module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Step
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Room

/-! Repeated transfer along the normal, with its reflected norm identified as a prediction in the past. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset MeasureTheory Ratio.Trace.Shift
open Report Deficit.Subspace
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {β : ℝ} {p : ℤ} {R r d k : ℕ} {x : Fin k → Site}

/-- One unit of transfer is one normal lattice step. -/
def normal : Normal := Normal.axis 0

/-- A common even difference costs at most twice the one-step bound. -/
theorem transfer (hs : IsReflectionPositiveState ν.toMeasure)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (b : ℕ) :
    IsBound ν normal ((tau normal.v ^ 2 - 1)^b * tau normal.v ^ (d/r*b))
      ((2*(r:ℝ)/d)^b) := by
  let l := d / r
  have ht : IsBound ν normal (tau normal.v) 1 := .tau hs (by rw [normal.ht_v]; norm_num)
  have h₁ := (ht.add hs .one).mul (step hs normal l) (by norm_num)
  rw [show (tau normal.v + 1) * ((tau normal.v - 1) * tau normal.v^l) =
    (tau normal.v^2 - 1) * tau normal.v^l by ring] at h₁
  have h₂ : (1+1) * (1 / (2*(l:ℝ) + 1)) ≤ 2*(r:ℝ)/d := by
    have h₃ : (d:ℝ) < (r:ℝ)*(l+1) := by exact_mod_cast Nat.lt_mul_div_succ d hr
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) l]
  rw [pow_mul,← mul_pow]
  exact (h₁.mono h₂).pow (by positivity) _

theorem normal_eq (m : ℕ) : m • normal.v = Mirror.axis m := by
  funext a
  fin_cases a <;> simp [normal,Mirror.axis]

theorem above (h : ∀ a, p ≤ x a 0) :
    Above normal (2*p) (appellAt i j ν R x) := by
  refine ⟨Mirror.appell_continuous _,univ.image x,?_,?_⟩
  · intro σ τ he
    unfold appellAt Tensor.appell Tensor.corrected
    refine sum_congr rfl fun A _ => congrArg₂ (· * ·) (prod_congr rfl fun a _ => ?_) rfl
    have ha : σ (x a) = τ (x a) := he _ (mem_image_of_mem x (mem_univ a))
    simp only [signalAt,amp,ha]
  · intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    rw [normal,Normal.axis_ht]
    exact mul_le_mul_of_nonneg_left (h a) (by norm_num)

theorem form_past (h : Threshold.BoundaryState β ν)
    {F : SpinConfiguration N → ℝ} (hf : Above normal (2*p) F) :
    size ν normal (2*p) F ^ 2 =
      ∫ σ, ν.toMeasure[F | past N p] σ ^ 2 ∂ν.toMeasure := by
  have he (σ : SpinConfiguration N) : σ ∘ normal.mirror (2*p) = Deficit.flip p σ :=
    funext fun x => congrArg σ (Mirror.reflect_eq p x).symm
  rw [size_sq (Current.signed h).1 hf,form]
  simp only [he]
  refine Mirror.Small.pairing h hf.continuous ?_
  obtain ⟨S,hS,hs⟩ := hf.support
  intro σ τ hh
  refine hS fun y hy => hh _ ?_
  have h₁ := hs y hy
  rw [normal,Normal.axis_ht] at h₁
  change p ≤ y 0
  omega

theorem form_drawn (h : Threshold.BoundaryState β ν)
    {F : SpinConfiguration N → ℝ} (hf : Above normal (2*p) F) :
    (∫ σ, drawn ν p F σ ^ 2 ∂ν.toMeasure) = size ν normal (2*p) F ^ 2 := by
  rw [form_past h hf]
  refine integral_congr_ae ?_
  filter_upwards [predict_draw ν p (continuous_bound hf.continuous)] with σ hσ
  rw [hσ]
  rfl

theorem form_forecast (h : Threshold.BoundaryState β ν)
    (hf : Above normal (2*p) (appellAt i j ν R x)) :
    size ν normal (2*p) (appellAt i j ν R x) = forecast i j ν R 2 p x := by
  rw [← Real.sqrt_sq (size_nonneg (ν := ν) (n := normal) (k := 2*p)
    (F := appellAt i j ν R x)),form_past h hf,forecast]
  simp only [appellPast,sq_abs,Nat.cast_ofNat,Real.sqrt_eq_rpow]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
