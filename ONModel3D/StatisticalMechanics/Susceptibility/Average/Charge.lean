module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Graph
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Basic

/-! The real part of any product of same-sign charges has nonnegative mean
in the orthogonal background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open MeasureTheory PhaseDiagram LeeYang
open FixedCenter.Large.Plane
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord coord_joinSpin)
open ExternalField.Decay (graphAction continuous_graphAction)
open Stiffness.Slab (profile)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {i j : Fin N} {u v : E → V} {J : E → ℝ} {f : V → ℝ} {W : V → Fin N → ℝ}

omit [Fintype V] in
theorem continuous_charges (i j : Fin N) (l : List V) :
    Continuous (Probe.charge i j l) := by
  have hc : Continuous (fun σ : V → Spin N => (l.map fun x => coord i j (σ x)).prod) := by
    induction l with
    | nil => exact continuous_const
    | cons x l ih =>
      exact ((continuous_coord i j).comp (continuous_apply x)).mul ih
  exact Complex.continuous_re.comp hc

omit [Fintype V] in
theorem product_place (hij : i ≠ j) (l : List V) (σ : V → Spin N) (z : V → Circle) :
    (l.map fun x => coord i j (place hij σ z x)).prod =
      ((l.map fun x => radius i j (σ x)).prod : ℂ) *
        (((l.map XY.evaluation).prod z : Circle) : ℂ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, Complex.ofReal_mul]
    change coord i j (place hij σ z x) * _ = _ *
      (((z x * (l.map XY.evaluation).prod z : Circle)) : ℂ)
    rw [place, coord_joinSpin, Circle.coe_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem bracket_charge (hij : i ≠ j) (l : List V) (σ : V → Spin N) :
    bracket i j u v J f σ (fun z => Probe.charge i j l (place hij σ z)) =
      (l.map fun x => radius i j (σ x)).prod *
        XY.fourier (charge u v) (coupling i j u v J f σ) (l.map XY.evaluation).prod := by
  rw [← bracket_character, ← bracket_const_mul]
  refine congrArg _ (funext fun z => ?_)
  change (l.map fun x => coord i j (place hij σ z x)).prod.re = _
  rw [product_place, Complex.re_ofReal_mul]
  rfl

theorem charge_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ x, 0 ≤ f x)
    (hW : ∀ x, W x i = 0 ∧ W x j = 0) (l : List V) :
    0 ≤ mean (graphAction u v J (W + profile i f) 0) (Probe.charge i j l) := by
  rw [← disintegrate hij hW (continuous_charges i j l), mean]
  refine div_nonneg (integral_nonneg fun σ => mul_nonneg ?_ (Real.exp_pos _).le)
    (LeeYang.partition_pos (continuous_graphAction _ _ _ _ _)).le
  rw [bracket_charge]
  refine mul_nonneg ?_ (XY.fourier_nonneg _ (coupling_nonneg u v hJ hf σ) _)
  induction l with
  | nil => exact zero_le_one
  | cons x l ih => exact mul_nonneg (radius_nonneg _) ih

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
