module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Ghost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Fourth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TwoPoint
import ONModel3D.StatisticalMechanics.Susceptibility.Average.Relative

/-! The common exterior point gives the aligned XY law. Erasing it
keeps exactly the interior bonds of the free law. Thus the cost of
changing between the two boundary conditions is at most two arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge
open StatisticalMechanics.Susceptibility.Average.Rotor (relative integral_relative)
open scoped InnerProductSpace

variable {Λ : Finset Site} {β γ : ℝ}

/-- This pairing does not require a stationary measure. -/
def pair (μ : ProbabilityMeasure (SpinConfiguration 2)) (x y : Site) : ℝ :=
  ∫ σ, ⟪(σ x).val, (σ y).val⟫_ℝ ∂μ.toMeasure

/-- Spin along the aligned direction with the exterior of Λ fixed. -/
def arm (β : ℝ) (Λ : Finset Site) (x : Site) : ℝ :=
  ∫ σ, ⟪(σ x).val, XY.axis.val⟫_ℝ ∂(XY.plusLaw β Λ).toMeasure

theorem pair_charge (μ : ProbabilityMeasure (SpinConfiguration 2)) (x y : ↥Λ) :
    pair μ x.val y.val = readings μ
      (observe (XY.chargeTest (XY.evaluation x / XY.evaluation y) 1)) := by
  rw [pair, readings]
  apply integral_congr_ae
  filter_upwards with σ
  change ⟪(σ x.val).val, (σ y.val).val⟫_ℝ =
    XY.re (XY.point (σ x.val) / XY.point (σ y.val) * 1)
  rw [XY.inner_eq,mul_one]

theorem arm_charge (β : ℝ) (x : ↥Λ) :
    arm β Λ x.val =
      readings (XY.plusLaw β Λ) (observe (XY.chargeTest (XY.evaluation x) 1)) := by
  rw [arm, readings]
  apply integral_congr_ae
  filter_upwards with σ
  change ⟪(σ x.val).val, XY.axis.val⟫_ℝ = XY.re (XY.point (σ x.val) * 1)
  rw [XY.inner_eq,XY.point_axis,div_one,mul_one]

namespace Ghost

def vertex (Λ : Finset Site) (x : Site) : Option ↥Λ :=
  if h : x ∈ Λ then some ⟨x,h⟩ else none

def graph (Λ : Finset Site) (hβ : 0 ≤ β) : Graph (Option ↥Λ) ↥(incidentBonds Λ) where
  left e := vertex Λ e.val.1
  right e := vertex Λ (target e.val)
  coupling _ := β
  nonneg _ := hβ

private theorem inside (x : Site) (z : Option ↥Λ → Circle) :
    XY.inside Λ x (relative ↥Λ z) = z (vertex Λ x) / z none := by
  by_cases hx : x ∈ Λ
  · simp only [XY.inside, vertex, dite_eq_left hx]
    rfl
  simp [XY.inside, vertex, hx]

private theorem relative_weight (hβ : 0 ≤ β) (J : ↥(incidentBonds Λ) → ℝ)
    (z : Option ↥Λ → Circle) :
    XY.angleWeight (graph Λ hβ).charge J 1 z =
      XY.angleWeight (XY.bondCharge Λ) J 1 (relative ↥Λ z) := by
  have he (e : ↥(incidentBonds Λ)) :
      XY.bondCharge Λ e (relative ↥Λ z) = (graph Λ hβ).charge e z := by
    change XY.inside Λ e.val.1 (relative ↥Λ z) /
      XY.inside Λ (target e.val) (relative ↥Λ z) = _
    rw [inside,inside,div_div_div_cancel_right]
    rfl
  simp only [XY.angleWeight,he]

private theorem relative_fourier (hβ : 0 ≤ β) (J : ↥(incidentBonds Λ) → ℝ)
    (P : XY.Charge (Option ↥Λ)) (p : XY.Charge ↥Λ)
    (he : ∀ z, P z = p (relative ↥Λ z)) :
    XY.fourier (graph Λ hβ).charge J P = XY.fourier (XY.bondCharge Λ) J p := by
  rw [XY.fourier,XY.fourier]
  simp only [XY.coefficient,XY.partition,relative_weight hβ,he]
  exact congrArg₂ (· / ·)
    (integral_relative ((XY.continuous_re.comp (map_continuous p)).fun_mul
      (XY.continuous_angleWeight _ _ _)))
    (integral_relative (XY.continuous_angleWeight _ _ _))

theorem free_coupling (hβ : 0 ≤ β) :
    (graph Λ hβ).weaken (mask none) = XY.freeCoupling β Λ Λ := by
  funext e
  by_cases h : e.val.1 ∈ Λ <;> by_cases h' : target e.val ∈ Λ <;>
    simp [Graph.weaken, graph, vertex, mask, XY.freeCoupling, h, h']

theorem pair_plus (hβ : 0 ≤ β) (x y : ↥Λ) :
    response (graph Λ hβ) 1 (some x) (some y) = pair (XY.plusLaw β Λ) x.val y.val := by
  rw [response_one, pair_charge _ x y, XY.readings_charge_one,
    XY.plusLaw_moment β (Finset.Subset.refl Λ)]
  refine relative_fourier hβ _ _ _ fun z => ?_
  exact (div_div_div_cancel_right (z (some x)) (z (some y)) (z none)).symm

theorem pair_free (hβ : 0 ≤ β) (x y : ↥Λ) :
    response (graph Λ hβ) (mask none) (some x) (some y) = pair (XY.freeLaw β Λ) x.val y.val := by
  rw [response, free_coupling, pair_charge _ x y, XY.readings_charge_one,
    XY.freeLaw_moment β (Finset.Subset.refl Λ)]
  simp only [mask, reduceCtorEq, ↓reduceIte, Real.sqrt_one, one_mul]
  refine relative_fourier hβ _ _ _ fun z => ?_
  exact (div_div_div_cancel_right (z (some x)) (z (some y)) (z none)).symm

theorem arm_eq (hβ : 0 ≤ β) (x : ↥Λ) :
    response (graph Λ hβ) 1 (some x) none = arm β Λ x.val := by
  rw [response_one, arm_charge β x, XY.readings_charge_one,
    XY.plusLaw_moment β (Finset.Subset.refl Λ)]
  exact relative_fourier hβ _ _ _ fun _ => rfl

end Ghost

theorem arm_nonneg (hβ : 0 ≤ β) {x : Site} (hx : x ∈ Λ) : 0 ≤ arm β Λ x := by
  rw [← Ghost.arm_eq hβ (⟨x,hx⟩ : ↥Λ)]
  exact response_nonneg _ _ _ _

theorem arm_mono (hβ : 0 ≤ β) (hle : β ≤ γ) {x : Site} (hx : x ∈ Λ) :
    arm β Λ x ≤ arm γ Λ x := by
  let a : ↥Λ := ⟨x,hx⟩
  rw [arm_charge β a, arm_charge γ a, readings, readings, XY.plusLaw, XY.plusLaw,
    integral_updateLaw, integral_updateLaw]
  exact XY.resample_charge_le hβ hle (Finset.Subset.refl Λ) _ _ _

/-- The finite-volume analogue of the two-singleton term in (1). -/
theorem pair_plus_le (hβ : 0 ≤ β) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    pair (XY.plusLaw β Λ) x y ≤ pair (XY.freeLaw β Λ) x y + arm β Λ x * arm β Λ y := by
  let a : ↥Λ := ⟨x,hx⟩
  let b : ↥Λ := ⟨y,hy⟩
  have h := Ghost.delete (Ghost.graph Λ hβ) none (some b) (some a)
  rw [response_comm _ _ none, Ghost.pair_plus, Ghost.pair_free, Ghost.arm_eq, Ghost.arm_eq] at h
  exact h

theorem pair_free_le (hβ : 0 ≤ β) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    pair (XY.freeLaw β Λ) x y ≤ spinTwoPoint (XY.freeState β) (y-x) := by
  let a : ↥Λ := ⟨x,hx⟩
  let b : ↥Λ := ⟨y,hy⟩
  rw [← integral_spin_inner_eq (XY.freeState_stationary hβ), ← pair,
    pair_charge _ a b, pair_charge _ a b]
  exact XY.readings_le_free_cluster hβ le_rfl (Finset.Subset.refl Λ)
    eventually_subset_box (XY.freeState_cluster β) _ 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose
end
