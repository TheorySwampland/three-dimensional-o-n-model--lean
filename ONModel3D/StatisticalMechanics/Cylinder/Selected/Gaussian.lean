module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Mirror
public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Gaussian
import Mathlib.Tactic

/-! Gaussian domination on rectangular tori with a homogeneous real field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory
open High (Torus)
open PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped Topology InnerProductSpace

variable {N L a b d : ℕ+} {β ρ m δ h ε : ℝ}

open Finset
open FixedCenter FixedCenter.Moderate.Domination

theorem weight_eq (σ : Torus a b d → Spin N) :
    (∏ e, link β (σ (site a b d (e,false))) (σ (site a b d (e,true)))) =
      torusWeight β (High.box a b d) σ := by
  rw [torusWeight, torusEnergy, ← Fintype.sum_prod_type', Finset.mul_sum, Real.exp_sum]
  rfl

theorem weighted (hβ : 0 ≤ β) (ha : Even a.val) (hb : Even b.val) (hd : Even d.val)
    (c : Fin N) (t : (Torus a b d × Fin 3) × Bool → ℝ) {w : Spin N → ℝ}
    (hw : Continuous w) (hw' : ∀ x, 0 ≤ w x) :
    (∫ σ, (∏ e, Moderate.Domination.kernel (noise N) (coordinateFeature β c)
      (t (e,false)) (t (e,true)) (σ (site a b d (e,false))) (σ (site a b d (e,true)))) *
        ∏ i, w (σ i) ∂spinProduct N (Torus a b d)) ≤
      ∫ σ, torusWeight β (High.box a b d) σ * ∏ i, w (σ i) ∂spinProduct N (Torus a b d) := by
  obtain ⟨D,hD⟩ := Concentration.envelope hβ c t
  have hk (p : ℝ) (x y : Spin N) :
      Moderate.Domination.kernel (noise N) (coordinateFeature β c) p p x y = link β x y := by
    simp [kernel_coordinate c hβ]
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hi : Integrable (fun σ => torusWeight β (High.box a b d) σ * ∏ i, w (σ i))
      (spinProduct N (Torus a b d)) :=
    ((continuous_torusWeight N β _).mul
      (continuous_finsetProd _ fun i _ => hw.comp (continuous_apply i))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have h := total_le (site := site a b d) hD (sphereLaw N) hw.measurable
    (W := max 1 K) (le_max_left _ _) (fun x => (hK x (Set.mem_univ _)).trans (le_max_right _ _))
    (exists_mirror ha hb hd) hw' (K := link β)
    (fun p x y => (hk (t p) x y).symm ▸ (link_pos β x y).le)
    (fun p x y => (hk (t p) x y).le)
    (by simpa only [weight_eq] using hi) id
  simp only [total, weight_eq] at h
  exact h

theorem gaussian (hβ : 0 < β) (ha : Even a.val) (hb : Even b.val) (hd : Even d.val)
    (u : Fin N) (h : ℝ) (c : Fin N) (g : Torus a b d × Fin 3 → ℝ) :
    (∫ σ, Real.exp (∑ e, g e * ((σ e.1).val c -
      (σ (FixedCenter.Large.target (High.box a b d) e)).val c))
        ∂(Activation.fieldLaw β (High.box a b d) u h).toMeasure) ≤
      Real.exp ((∑ e, g e ^ 2) / (2 * β)) := by
  let w (x : Spin N) := Real.exp (h * x.val u)
  have hw : Continuous w := by unfold w; fun_prop
  let t (q : (Torus a b d × Fin 3) × Bool) := if q.2 then g q.1 / β else 0
  have he (σ : Torus a b d → Spin N) : Real.exp (h * Activation.total u σ) = ∏ i, w (σ i) := by
    rw [Activation.total, mul_sum, Real.exp_sum]
  rw [Activation.integral_fieldLaw, div_le_iff₀ (Activation.fieldFactor_pos _ _ _ _),
    Activation.fieldFactor, integral_torusLaw, integral_torusLaw, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (torusPartition_pos _ _ _)]
  have hw' (σ : Torus a b d → Spin N) := mul_comm (∏ i, w (σ i))
    (torusWeight β (High.box a b d) σ)
  simp only [he, hw']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (weighted hβ.le ha hb hd c t hw (fun _ => (Real.exp_pos _).le)) (Real.exp_pos _).le)
  rw [← integral_const_mul]
  refine le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only
  rw [mul_right_comm, ← mul_assoc, ← weight_eq, Finset.sum_div, Real.exp_sum,
    Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine congrArg (· * ∏ i, w (σ i)) (prod_congr rfl fun e _ => ?_)
  dsimp only [t, Bool.false_eq_true, ite_false, ite_true]
  rw [kernel_coordinate c hβ.le, ← mul_assoc, ← Real.exp_add]
  refine congrArg (fun z => Real.exp z * link β (σ (site a b d (e,false))) (σ (site a b d (e,true)))) ?_
  change g e * ((σ e.1).val c - (σ (Large.target (High.box a b d) e)).val c) = g e ^ 2 / (2 * β) +
    (β * (g e / β - 0) * ((σ e.1).val c - (σ (Large.target (High.box a b d) e)).val c) -
      β * (0 - g e / β) ^ 2 / 2)
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
end
