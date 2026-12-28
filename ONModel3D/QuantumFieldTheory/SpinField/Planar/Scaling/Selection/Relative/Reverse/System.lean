module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.Leading

/-! The reverse prediction on a moving formal chart. Its input
coordinate is expressed in terms of the output coordinate. Thus
the probability identity substitutes the forward step after taking
the expectation. Deleting a parent output removes dependence on
the conditional update at the child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse

open Filter Module MvPowerSeries
open scoped Topology

variable {ι : Type} {E W : Type*} [Fintype ι] [AddCommGroup W] [Module (MvPowerSeries ι ℝ) W]

structure System (F : ι → MvPowerSeries ι ℝ) (E W : Type*)
    [AddCommGroup W] [Module (MvPowerSeries ι ℝ) W] where
  value : W →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ
  condition : Site → Module.End (MvPowerSeries ι ℝ) W
  idempotent : ∀ i w, condition i (condition i w) = condition i w
  parent : Site → Site
  root : ∀ i, ∀ᶠ n : ℕ in atTop, parent^[n] i = 0
  backward : W →+ W
  erased : Site → W → W
  delete : ∀ i w, condition (parent i) (backward w) = erased i w
  cancel : ∀ i w, erased i (condition i w) = erased i w
  predict : E → E
  initial : W → E
  embed : E → W
  restrict : ∀ w, initial (backward w) = predict (initial w)
  remainder : ∀ w, ∃ u : ι → W, w - embed (initial w) = ∑ i, (X i : MvPowerSeries ι ℝ) • u i
  reverse : ∀ w, value w = subst (step F) (value (backward w))

namespace System

variable {F : ι → MvPowerSeries ι ℝ} (R : System F E W)

def defect (i : Site) : W →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ :=
  R.value - R.value.comp (R.condition i)

theorem defect_apply (i : Site) (w : W) :
    R.defect i w = R.value w - R.value (R.condition i w) := rfl

theorem centered (i : Site) (w : W) :
    R.condition i (w - R.condition i w) = 0 := by rw [map_sub,R.idempotent,sub_self]

theorem deleted {i : Site} {w : W} (h : R.condition i w = 0) :
    R.condition (R.parent i) (R.backward w) = 0 := by
  rw [R.delete,← R.cancel i w,h,← R.delete,map_zero,map_zero]

theorem ancestor {i : Site} {w : W} (h : R.condition i w = 0) (n : ℕ) :
    R.condition (R.parent^[n] i) (R.backward^[n] w) = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact R.deleted ih

theorem restrict_iterate (w : W) (n : ℕ) :
    R.initial (R.backward^[n] w) = R.predict^[n] (R.initial w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',R.restrict,ih,Function.iterate_succ_apply']

def Decays : Prop :=
  ∀ (d : ι →₀ ℕ) (e : E), Tendsto (fun n =>
    coeff d (R.defect 0 (R.embed (R.predict^[n] e)))) atTop (𝓝 0)

/-- The first potentially nonzero defect acts only on the undeformed
test. The nonlinear coefficients of the reverse prediction never
need to be iterated in a common norm. -/
theorem reduce (i : Site) (w : W) (d : ι →₀ ℕ)
    (h : ∀ u : ι →₀ ℕ, u.degree < d.degree → ∀ y, coeff u (R.defect i y) = 0) :
    coeff d (R.defect i w) = coeff d (R.defect i (R.embed (R.initial w))) := by
  classical
  obtain ⟨x,hx⟩ := R.remainder w
  rw [← sub_eq_zero,← map_sub,← map_sub,hx,map_sum,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul,smul_eq_mul,coeff_mul]
  refine Finset.sum_eq_zero fun a ha => ?_
  by_cases hz : a.1 = 0
  · rw [hz,coeff_zero_eq_constantCoeff_apply,constantCoeff_X,zero_mul]
  have ht := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp ha)
  rw [map_add] at ht
  have hn := mt (Finsupp.degree_eq_zero_iff _).mp hz
  rw [h a.2 (by omega),mul_zero]

end System
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse
end
