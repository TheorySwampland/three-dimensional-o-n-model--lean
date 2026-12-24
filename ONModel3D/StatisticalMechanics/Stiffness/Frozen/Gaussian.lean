module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Ergodic
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Signal
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SignalCost
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.FlowLimit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.GreenVariational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sums of one spin component over a finite set are sub-Gaussian around their
mean, with the inverse-distance energy of the set and a constant depending
only on the temperature. This holds for all states selected by a homogeneous
field, continuity/scalar-variance/signal.md (1) and projection.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology InnerProductSpace
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
open Sign (height foot upper height_upper foot_signs)

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {σ τ : SpinConfiguration N}

open Infrared
open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
  (sum_gradient_le_cost greenForm_le_of_pair)

theorem IsSelectedState.centered_exponential_le (hν : IsSelectedState β e H ν) (hβ : 0 < β)
    (f : Source N) (t : ℝ) : (∫ σ, Real.exp (t * Infrared.centered ν f σ) ∂ν.toMeasure) ≤
      Real.exp (t^2 * (greenForm f / β) / 2) := by
  obtain ⟨u, _, hu⟩ := (hν.ergodic hβ).exists_subseq hν.stationary f
  refine exponential_bound_of_limit (l := atTop)
    (A := fun n σ => t * couple (laplace (potential (u n) f)) σ)
    (fun _ => continuous_const.mul (continuous_couple _))
    (continuous_const.mul (continuous_centered ν f)) ?_ fun n => ?_
  · exact hu.mono fun σ hσ => hσ.const_mul t
  · refine (laplace_exponential_le hν.stationary hν.gibbs hβ _ t).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (cost_potential_le _ _) hβ.le)
        (sq_nonneg _)) (by norm_num)

/-- One component of the spins on a finite set. -/
def componentSource (u : Spin N) (U : Finset Site) : Source N :=
  ∑ x ∈ U, Finsupp.single x u.val

theorem pair_componentSource (u : Spin N) (U : Finset Site) (g : Site → SpinSpace N) :
    pair (componentSource u U) g = ∑ x ∈ U, ⟪u.val, g x⟫_ℝ := by
  rw [componentSource, pair_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pair, Finsupp.sum_single_index]
  exact inner_zero_left _

theorem component_cost (u : Spin N) (T : Finset Site) (g : Source N) :
    (∑ z ∈ T, ∑ d : Fin 3, (⟪u.val, g z⟫_ℝ - ⟪u.val, g (z + Pi.single d 1)⟫_ℝ)^2) ≤ cost g := by
  rw [Finset.sum_comm]
  refine le_trans ?_ (sum_gradient_le_cost (a := fun z : ↥T => z.val) Subtype.val_injective g)
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← Finset.sum_coe_sort T]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← inner_sub_right, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans_eq ?_) 2
  rw [norm_eq_of_mem_sphere, one_mul, norm_sub_rev]
  rfl

theorem exists_green_bound (N : ℕ+) : ∃ C : ℝ, 0 < C ∧ ∀ (u : Spin N) (U : Finset Site),
    greenForm (componentSource u U) ≤ C * rows U := by
  obtain ⟨C, hC, hf⟩ := Scalar.exists_flow_bound
  refine ⟨3 * C^2 * 520, by positivity, fun u U => greenForm_le_of_pair fun g => ?_⟩
  let k : Site →₀ ℝ := Finsupp.mapRange (fun v : SpinSpace N => ⟪u.val, v⟫_ℝ)
    (inner_zero_right _) g
  let T := neighborhood k.support
  have he (z : Site) (d : Fin 3) (h : k z ≠ k (z + Pi.single d 1)) : z ∈ T := by
    refine (endpoints_mem (e := (z,d)) (Λ := k.support) (mem_incident.mpr ?_)).1
    by_cases hz : z ∈ k.support
    · exact .inl hz
    · exact .inr (Finsupp.mem_support_iff.mpr fun hu =>
        h ((Finsupp.notMem_support_iff.mp hz).trans hu.symm))
  have hs := Scalar.signal_cost hC U T (fun _ => 1) k fun x => hf k x T he
  rw [pair_componentSource]
  have hr : (∑ x ∈ U, ∑ y ∈ U, |(1:ℝ)*1| / (1 + dist x y)) = rows U := by
    simp only [mul_one, abs_one, one_div]
    rfl
  rw [hr] at hs
  simp only [one_mul] at hs
  exact (sub_le_sub le_rfl (component_cost u T g)).trans hs

/-- The amplitudes along an axis are a sub-Gaussian environment, with one
constant for all fields, axes and directions. -/
theorem exists_signal (N : ℕ+) (hβ : 0 < β) : ∃ C : ℝ, 0 < C ∧
    ∀ (ν : ProbabilityMeasure (SpinConfiguration N)) (e u : Spin N) (H : ℝ),
      IsSelectedState β e H ν → 0 ≤ ⟪e.val, u.val⟫_ℝ →
        IsSignal ν.toMeasure (amplitude u) β (H * ⟪e.val,u.val⟫_ℝ)
          ⟪u.val, magnetization ν⟫_ℝ C := by
  obtain ⟨C, hC, hg⟩ := exists_green_bound N
  refine ⟨C / β, by positivity, fun ν e u H hν hu => ?_⟩
  refine ⟨measurable_amplitude u, amplitude_mem u, fun U t => ?_⟩
  let h := ⟪u.val, magnetization ν⟫_ℝ
  let f := componentSource u U
  have hc (σ : SpinConfiguration N) : couple f σ = ∑ x ∈ U, height u (σ x) :=
    pair_componentSource u U _
  have hm : (∫ σ, couple f σ ∂ν.toMeasure) = U.card * h := by
    have hint (x : Site) : Integrable (fun σ : SpinConfiguration N => height u (σ x))
        ν.toMeasure := ((continuous_height u).comp
      (continuous_apply x)).integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [hc]
    rw [integral_finsetSum _ fun x _ => hint x, Finset.sum_congr rfl fun x _ => (?_ : _ = h),
      Finset.sum_const, nsmul_eq_mul]
    have ht := integral_translate x ν (continuous_component u.val)
    rw [(translationInvariant_iff ν).mp hν.stationary] at ht
    unfold h
    rw [inner_magnetization, ht]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change ⟪u.val, (σ x).val⟫_ℝ = ⟪u.val, (σ (x + 0)).val⟫_ℝ
    rw [add_zero]
  have hF : Continuous fun σ => Real.exp (t * Infrared.centered ν f σ) :=
    (continuous_const.mul (continuous_centered ν f)).rexp
  have hi := hν.integral_frozen hβ u hu hF
  have he (σ : SpinConfiguration N) (ω : Site → Bool) :
      Infrared.centered ν f (paint u σ ω) = excess (amplitude u σ) U h ω := by
    rw [Infrared.centered, hm, hc, excess, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    exact congrArg (· - _) (Finset.sum_congr rfl fun x _ => height_paint u σ ω x)
  simp only [he] at hi
  rw [← hi]
  refine (hν.centered_exponential_le hβ f t).trans (Real.exp_le_exp.mpr ?_)
  have hr : 0 ≤ C * rows U := (greenForm_nonneg f).trans (hg u U)
  have hd := div_le_div_of_nonneg_right (hg u U) hβ.le
  have := mul_le_mul_of_nonneg_left hd (sq_nonneg t)
  have h0 : 0 ≤ t^2 * (C * rows U / β) := mul_nonneg (sq_nonneg t) (div_nonneg hr hβ.le)
  calc
    _ ≤ t^2 * (C * rows U / β) := by linarith only [this, h0]
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
