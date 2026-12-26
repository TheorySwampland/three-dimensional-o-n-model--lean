module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Gaussian
import Mathlib.Tactic

/-! Gaussian domination with a common single-site weight, including a homogeneous real field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open Cylinder.Periodic (T)

open FixedCenter FixedCenter.Moderate.Domination
open Concentration (site)

variable {N L : ℕ+} {n : ℕ} [NeZero n] {β h : ℝ}

theorem weighted (hβ : 0 ≤ β) (hn : Even n) (hL : Even L.val)
    (c : Fin N) (t : (T n L × Fin 3) × Bool → ℝ) {w : Spin N → ℝ}
    (hw : Continuous w) (hw' : ∀ x, 0 ≤ w x) :
    (∫ σ, (∏ e, Moderate.Domination.kernel (noise N) (coordinateFeature β c)
      (t (e,false)) (t (e,true)) (σ (site n L (e,false))) (σ (site n L (e,true)))) *
        ∏ i, w (σ i) ∂spinProduct N (T n L)) ≤
      ∫ σ, torusWeight β (prismMap n L.val) σ * ∏ i, w (σ i) ∂spinProduct N (T n L) := by
  obtain ⟨D,hD⟩ := Concentration.envelope hβ c t
  have hk (p : ℝ) (x y : Spin N) :
      Moderate.Domination.kernel (noise N) (coordinateFeature β c) p p x y = link β x y := by
    simp [kernel_coordinate c hβ]
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hi : Integrable (fun σ => torusWeight β (prismMap n L.val) σ * ∏ i, w (σ i))
      (spinProduct N (T n L)) :=
    ((continuous_torusWeight N β _).mul
      (continuous_finsetProd _ fun i _ => hw.comp (continuous_apply i))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have h := total_le (site := site n L) hD (sphereLaw N) hw.measurable
    (W := max 1 K) (le_max_left _ _) (fun x => (hK x (Set.mem_univ _)).trans (le_max_right _ _))
    (Concentration.exists_mirror hn hL) hw' (K := link β)
    (fun p x y => (hk (t p) x y).symm ▸ (link_pos β x y).le)
    (fun p x y => (hk (t p) x y).le)
    (by simpa only [Concentration.weight_eq] using hi) id
  simp only [total, Concentration.weight_eq] at h
  exact h

theorem gaussian (hβ : 0 < β) (hn : Even n) (hL : Even L.val) (a : Fin N) (h : ℝ)
    (c : Fin N) (g : T n L × Fin 3 → ℝ) :
    (∫ σ, Real.exp (∑ e, g e * ((σ e.1).val c -
      (σ (FixedCenter.Large.target (prismMap n L.val) e)).val c))
        ∂(Activation.fieldLaw β (prismMap n L.val) a h).toMeasure) ≤
      Real.exp ((∑ e, g e ^ 2) / (2 * β)) := by
  let w (x : Spin N) := Real.exp (h * x.val a)
  have hw : Continuous w := by unfold w; fun_prop
  let t (d : (T n L × Fin 3) × Bool) := if d.2 then g d.1 / β else 0
  have he (σ : T n L → Spin N) : Real.exp (h * Activation.total a σ) = ∏ i, w (σ i) := by
    rw [Activation.total, mul_sum, Real.exp_sum]
  rw [Activation.integral_fieldLaw, div_le_iff₀ (Activation.fieldFactor_pos _ _ _ _),
    Activation.fieldFactor, integral_torusLaw, integral_torusLaw, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (torusPartition_pos _ _ _)]
  have hw' (σ : T n L → Spin N) := mul_comm (∏ i, w (σ i))
    (torusWeight β (prismMap n L.val) σ)
  simp only [he, hw']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (weighted hβ.le hn hL c t hw (fun _ => (Real.exp_pos _).le)) (Real.exp_pos _).le)
  rw [← integral_const_mul]
  refine le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only
  rw [mul_right_comm, ← mul_assoc, ← Concentration.weight_eq, Finset.sum_div, Real.exp_sum,
    Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine congrArg (· * ∏ i, w (σ i)) (prod_congr rfl fun e _ => ?_)
  dsimp only [t, Bool.false_eq_true, ite_false, ite_true]
  rw [kernel_coordinate c hβ.le, ← mul_assoc, ← Real.exp_add]
  refine congrArg (fun z => Real.exp z * link β (σ (site n L (e,false))) (σ (site n L (e,true)))) ?_
  change g e * ((σ e.1).val c - (σ (Large.target (prismMap n L.val) e)).val c) = g e ^ 2 / (2 * β) +
    (β * (g e / β - 0) * ((σ e.1).val c - (σ (Large.target (prismMap n L.val) e)).val c) -
      β * (0 - g e / β) ^ 2 / 2)
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
