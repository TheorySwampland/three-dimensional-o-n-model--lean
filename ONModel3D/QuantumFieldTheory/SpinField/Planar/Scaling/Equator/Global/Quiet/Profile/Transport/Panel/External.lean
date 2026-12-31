module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Panel.Center
import Mathlib.Tactic.Positivity

/-! After averaging the detector noise, the spin integrals
contain the physical magnetic word and its translation velocity.
The exterior test is retained unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height
open Chain.Detector (joint)
open Response.Probe (Sample Bounds normal)
open Equator.Trace.Source.Local.Report (mark mark_square markCost noise_eq noiseCost)
open Selection.Observation.Estimate.Ward
open scoped Classical

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {T : Grid.Table I} {A : Finset Site} {L h a B : ℝ}
    {V : I → Chain.Label → Fin 2 → Observable} {n : ℕ}

open QFTInfra.Foundation
open Detector (picked position factor)
open Equator.Trace.Source.Local
open Chain (MeanAbs)
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Change

variable {U : Set (Point 2)} {K M D E w R : ℝ} {s : Spacing} {Z : Stokes.Potential}

open Report (Plan)
variable {J : Chain.Jet} {H : Chain.Potential} {e : Fin n ↪ I × Fin 2}
  {P : Plan T J H w} {c B₀ B₁ : ℝ}

open Detector (marks)
open Report.External (extend product variation product_eq continuous_product)
open Chain (translation)

private theorem word_le (f : Fin n → ℝ) :
    |∏ i, f i| ≤ 1 + ∑ i, |f i| ^ n := by
  cases isEmpty_or_nonempty (Fin n)
  · simp
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |f i|) Finset.univ_nonempty
  have hp : |∏ j, f j| ≤ |f i| ^ n := by
    rw [Finset.abs_prod, ← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hi
  exact hp.trans ((Finset.single_le_sum (f := fun j => |f j| ^ n)
    (fun _ _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

omit [Fintype I] in
theorem word_bound (ht : Bounds ν h a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (hx : WallTest r X) (e : Fin n ↪ I × Fin 2) :
    |∫ σ, X σ * Report.magnetic T e σ ∂ν.toMeasure| ≤ Rigid.centerCost a B n := by
  let f (σ : SpinConfiguration 2) (i : Fin n) := T.signal (e i) σ
  have hm (i) := (ht.signal (e i)).abs_moment ha hB n
  have hi : Integrable (fun σ => ∑ i, |f σ i| ^ n) ν.toMeasure :=
    integrable_finsetSum _ fun i _ => (hm i).1
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const (1 : ℝ)).add hi)
    (.of_forall fun σ => ?_)).trans ?_
  · rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hx.unit _)).trans (word_le (f σ))
  rw [integral_add' (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun i _ => (hm i).1)]
  exact add_le_add le_rfl (by simpa only [Fintype.card_fin] using
    Response.Price.sum_uniform (fun i => (hm i).2))

variable {z : Spacing → Spacing} {x v : Fin n → Point 2} {l : Fin n → Fin 2}

theorem external (P : Plan (extend T z s h x) J H w)
    (ht : Bounds ν h a B (extend T z s h x)) (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B)
    (hx : WallTest r X) (hc : Continuous X) (hv : ∀ i, J (x i) = translation (v i))
    (h₀ : Tested ν r P (marks I l) 0 B₀) (h₁ : Tested ν r P (marks I l) 1 B₁) :
    (h ^ 4)^n * |(∑ i, ∫ σ, variation z s h x l v i σ * X σ ∂ν.toMeasure) -
      ∑ i, (P i).value ν (X * product z s h x l)| ≤ B₀+(B₀+B₁)*Rigid.centerCost a B n := by
  have he := h₀.centered h₁ hx (word_bound ht ha hB hx _)
  have hp (i : Fin n) : picked (extend T z s h x) J (marks I l) i =
      fun σ => (h^4)^n * variation z s h x l v i σ :=
    funext (Report.External.picked_eq T z s h l i (hv i))
  rw [← Report.average_eq P ht hh ha hB (show Continuous (X * product z s h x l) from
    hc.mul (continuous_product z s h x l))]
  simp only [hp,product_eq,mul_assoc ((h^4)^n),mul_left_comm (X _) ((h^4)^n),
    integral_const_mul,← mul_sub,mul_left_comm (Report.average ν P _) ((h^4)^n),
    ← Finset.mul_sum] at he
  rw [abs_mul,abs_of_pos (by positivity : 0 < (h^4)^n)] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
