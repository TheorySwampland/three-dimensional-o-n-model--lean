module

public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Mirror
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Coordinate
import Mathlib.Tactic

/-! Gaussian domination of arbitrary edge tables for the true periodic law.
The feature kernel absorbs the full source term and its quadratic correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration

open MeasureTheory Finset
open scoped InnerProductSpace

open FixedCenter.Moderate.Domination
open FixedCenter
open FixedCenter.Large (prismMap)
open Cylinder.Periodic (T)
open PhaseDiagram

variable {N L : ℕ+} {n : ℕ} [NeZero n] {β : ℝ}

theorem envelope {B : Type} [Finite B] (hβ : 0 ≤ β) (c : Fin N) (t : B → ℝ) :
    ∃ D, Enveloped (noise N) (fun b => coordinateFeature β c (t b)) D := by
  refine exists_envelope (φ := coordinateFeature β c) (fun p => ?_)
    (fun p => ⟨fun g => Real.exp (β / 2) * tower (√β * (1 + |p|)) g,
      ((continuous_tower _).const_mul _).measurable, (memLp_tower _).const_mul _, fun x g => ?_⟩) t
  · have h : Continuous (Function.uncurry (coordinateFeature (N := N) β c p)) :=
      (continuous_const.sub (continuous_const.mul
        (((continuous_shifted c p).comp continuous_fst).norm.pow 2))).rexp.mul
        (continuous_wave.comp (f := fun z : Spin N × (Fin N → ℝ) => (√β • shifted c p z.1, z.2))
          ((((continuous_shifted c p).comp continuous_fst).const_smul √β).prodMk continuous_snd))
    exact h.measurable
  · rw [coordinateFeature, abs_of_pos (mul_pos (Real.exp_pos _) (wave_pos _ _))]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (wave_le ?_ g) (wave_pos _ _).le (Real.exp_pos _).le
    · exact sub_le_self _ (by positivity)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg β)]
      exact mul_le_mul_of_nonneg_left (norm_shifted_le c p x) (Real.sqrt_nonneg β)

theorem weight_eq (σ : T n L → Spin N) :
    (∏ e, link β (σ (site n L (e,false))) (σ (site n L (e,true)))) =
      torusWeight β (prismMap n L.val) σ := by
  rw [torusWeight, torusEnergy, ← Fintype.sum_prod_type', Finset.mul_sum, Real.exp_sum]
  rfl

theorem feature_bound (hβ : 0 ≤ β) (hn : Even n) (hL : Even L.val)
    (c : Fin N) (t : (T n L × Fin 3) × Bool → ℝ) :
    (∫ σ, ∏ e, Moderate.Domination.kernel (noise N) (coordinateFeature β c) (t (e,false)) (t (e,true))
      (σ (site n L (e,false))) (σ (site n L (e,true))) ∂spinProduct N (T n L)) ≤
      torusPartition N β (prismMap n L.val) := by
  obtain ⟨D,hD⟩ := envelope hβ c t
  have hk (p : ℝ) (x y : Spin N) :
      Moderate.Domination.kernel (noise N) (coordinateFeature β c) p p x y = link β x y := by
    simp [kernel_coordinate c hβ]
  have hi := integrable_torusWeight N β (prismMap n L.val)
  have h := total_le (site := site n L) hD (sphereLaw N)
    (w := fun _ => 1) measurable_const (W := 1) le_rfl (fun _ => by simp)
    (exists_mirror hn hL) (fun _ => zero_le_one) (K := link β)
    (fun p x y => (hk (t p) x y).symm ▸ (link_pos β x y).le)
    (fun p x y => (hk (t p) x y).le) (by simpa only [weight_eq, prod_const_one, mul_one] using hi) id
  simp only [total, weight_eq, prod_const_one, mul_one] at h
  exact h

theorem gaussian (hβ : 0 < β) (hn : Even n) (hL : Even L.val)
    (c : Fin N) (g : T n L × Fin 3 → ℝ) :
    (∫ σ, Real.exp (∑ e, g e * ((σ e.1).val c -
      (σ (Large.target (prismMap n L.val) e)).val c)) ∂Cylinder.Periodic.law N L β n) ≤
      Real.exp ((∑ e, g e ^ 2) / (2 * β)) := by
  let t (d : (T n L × Fin 3) × Bool) := if d.2 then g d.1 / β else 0
  rw [Cylinder.Periodic.law, integral_torusLaw, div_le_iff₀ (torusPartition_pos _ _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (feature_bound hβ.le hn hL c t)
    (Real.exp_pos _).le)
  rw [← integral_const_mul]
  refine le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only
  rw [← weight_eq, Finset.sum_div, Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  dsimp only [t, Bool.false_eq_true, ite_false, ite_true]
  rw [kernel_coordinate c hβ.le, ← mul_assoc, ← Real.exp_add]
  refine congrArg (fun z => Real.exp z * link β (σ (site n L (e,false))) (σ (site n L (e,true)))) ?_
  change g e * ((σ e.1).val c - (σ (Large.target (prismMap n L.val) e)).val c) = g e ^ 2 / (2 * β) +
    (β * (g e / β - 0) * ((σ e.1).val c - (σ (Large.target (prismMap n L.val) e)).val c) -
      β * (0 - g e / β) ^ 2 / 2)
  field_simp
  ring


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration
end
