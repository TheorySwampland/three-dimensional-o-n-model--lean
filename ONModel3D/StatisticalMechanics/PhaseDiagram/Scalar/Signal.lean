module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SignalCost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Gaussian
import ONModel3D.StatisticalMechanics.PhaseDiagram.Endpoint
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.GreenVariational
import Mathlib.Tactic.Ring

/-! The centered exponential moment for mixed-sign scalar sources,
continuity/scalar-variance/signal.md, equations (1), (4)–(6). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory Infrared
open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
  (sum_gradient_le_cost greenForm_le_of_pair)
open scoped InnerProductSpace

private noncomputable def signalSource (S : Finset Site) (b : Site → ℝ) : Source 1 :=
  ∑ x ∈ S, b x • (Finsupp.single x (EuclideanSpace.single 0 1) : Source 1)

private theorem signal_pair (S : Finset Site) (b : Site → ℝ) (g : Site → SpinSpace 1) :
    pair (signalSource S b) g = ∑ x ∈ S, b x * g x 0 := by
  rw [signalSource, pair_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.smul_single, pair, Finsupp.sum_single_index, real_inner_smul_left,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  exact inner_zero_left _

private theorem signal_centered {ν : ProbabilityMeasure (SpinConfiguration 1)}
    (ht : IsTranslationInvariant ν) (S : Finset Site) (b : Site → ℝ) (σ : SpinConfiguration 1) :
    centered ν (signalSource S b) σ =
      ∑ x ∈ S, b x * ((σ x).val 0 - magnetization ν 0) := by
  have he (x : Site) : (∫ τ, (τ x).val 0 ∂ν.toMeasure) = magnetization ν 0 :=
    stationary_siteProbe ht x
  have hi (x : Site) : Integrable (fun τ => b x * (τ x).val 0) ν.toMeasure :=
    ((Ising.siteProbe x).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  simp only [centered, couple, signal_pair, integral_finsetSum _ (fun x _ => hi x),
    integral_const_mul, he, mul_sub, Finset.sum_sub_distrib]

private theorem scalar_cost (T : Finset Site) (g : Source 1) :
    (∑ z ∈ T, ∑ d : Fin 3, (g z 0 - g (z + Pi.single d 1) 0)^2) ≤ cost g := by
  rw [Finset.sum_comm]
  refine le_trans ?_ (sum_gradient_le_cost (a := fun z : ↥T => z.val) Subtype.val_injective g)
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← Finset.sum_coe_sort T]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Ising.norm_coordinate, PiLp.sub_apply, sq_abs, sub_sq_comm]
  exact le_rfl

private theorem signal_green {C : ℝ} (hC : 0 < C)
    (hf : ∀ (g : Site →₀ ℝ) (x : Site) (T : Finset Site),
      (∀ z : Site, ∀ d : Fin 3, g z ≠ g (z + Pi.single d 1) → z ∈ T) →
      |g x| ≤ C * ∑ z ∈ T, ∑ d : Fin 3, |g z - g (z + Pi.single d 1)| / (1 + dist x z)^2)
    (S : Finset Site) (b : Site → ℝ) :
    greenForm (signalSource S b) ≤
      3 * C^2 * 520 * (∑ x ∈ S, ∑ y ∈ S, |b x*b y| / (1+dist x y)) := by
  refine greenForm_le_of_pair fun g => ?_
  let u : Site →₀ ℝ := Finsupp.mapRange (fun v : SpinSpace 1 => v 0) rfl g
  let T := neighborhood u.support
  have he (z : Site) (d : Fin 3) (h : u z ≠ u (z + Pi.single d 1)) : z ∈ T := by
    refine (endpoints_mem (e := (z,d)) (Λ := u.support) (mem_incident.mpr ?_)).1
    by_cases hz : z ∈ u.support
    · exact .inl hz
    · exact .inr (Finsupp.mem_support_iff.mpr fun hu =>
        h ((Finsupp.notMem_support_iff.mp hz).trans hu.symm))
  rw [signal_pair]
  refine (sub_le_sub le_rfl (scalar_cost T g)).trans ?_
  exact signal_cost hC S T b u fun x => hf u x T he

theorem signal_bound
    (hf : ∃ C : ℝ, 0 < C ∧ ∀ (g : Site →₀ ℝ) (x : Site) (S : Finset Site),
      (∀ z : Site, ∀ d : Fin 3, g z ≠ g (z + Pi.single d 1) → z ∈ S) →
      |g x| ≤ C * ∑ z ∈ S, ∑ d : Fin 3, |g z - g (z + Pi.single d 1)| / (1 + dist x z)^2)
    {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 1)}
    (hb : 0 < β) (he : IsErgodicGibbsState β ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Site) (b : Site → ℝ),
      (∫ σ, Real.exp (∑ x ∈ S, b x * ((σ x).val 0 - magnetization ν 0)) ∂ν.toMeasure) ≤
        Real.exp (C * (∑ x ∈ S, ∑ y ∈ S, |b x*b y| / (1+dist x y))) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨3 * C^2 * 520 / β / 2, by positivity, fun S b => ?_⟩
  have hi := centered_exponential_bound he hb (signalSource S b) 1
  simp only [one_mul, one_pow, signal_centered he.2.1] at hi
  refine hi.trans (Real.exp_le_exp.mpr ?_)
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (signal_green hC h S b) hb.le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
