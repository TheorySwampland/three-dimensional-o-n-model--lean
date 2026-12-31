module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window.Uniform
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Product
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Quadratic

/-! Translate the local reading and all magnetic legs together. The
translated terms are a subset of the enlarged box sum. Their
covariances are nonnegative, including when legs coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window

open PhaseDiagram Synchronous
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm (relabel relabel_evaluation)

variable {d R k : ℕ} {β : ℝ}

def entry (β : ℝ) (p : XY.Charge Site) (P N : Tuple d R k) : ℝ :=
  cov (XY.freeState β) (cosine (charge P N)) (cosine p)

theorem entry_nonneg (hβ : 0 ≤ β) (p : XY.Charge Site) (P N : Tuple d R k) :
    0 ≤ entry β p P N :=
  cov_nonneg hβ (IsTest.cosine _).positive (IsTest.cosine _).positive

theorem uniform_cov (d R k : ℕ) (β : ℝ) (p : XY.Charge Site) :
    cov (XY.freeState β) (uniform d R k) (cosine p) =
      (factor R k)⁻¹ * ∑ P : Tuple d R k, ∑ N : Tuple d R k, entry β p P N := by
  simp only [uniform, plain, cov, entry, smul_mul_assoc, Finset.sum_mul, map_smul, map_sum,
    smul_eq_mul, Finset.sum_sub_distrib, mul_sub, mul_assoc]

private theorem shifted (hβ : 0 ≤ β) (p : XY.Charge Site) (x : Site) :
    E (XY.freeState β) (cosine (relabel (x + ·) p)) = E (XY.freeState β) (cosine p) := by
  have ht := integral_translate x (XY.freeState β) (cosine p).continuous
  rw [(translationInvariant_iff _).mp (XY.freeState_stationary hβ) x] at ht
  exact ht.symm

private def embed {x : Site} (hx : x ∈ box R) (P : Tuple d R k) : Tuple (d+1) R k :=
  fun i => ⟨x + (P i).val, add_mem hx (P i).property⟩

private theorem injective {x : Site} (hx : x ∈ box R) :
    Function.Injective (embed (d := d) (k := k) hx) := by
  intro P N h
  funext i
  exact Subtype.ext (add_left_cancel (congrArg Subtype.val (congrFun h i)))

private theorem leg_embed {x : Site} (hx : x ∈ box R) (P : Tuple d R k) :
    Wick.leg Subtype.val (embed hx P) = relabel (x + ·) (Wick.leg Subtype.val P) := by
  simp only [Wick.leg, map_prod, relabel_evaluation, embed]

private theorem entry_embed (hβ : 0 ≤ β) (p : XY.Charge Site) {x : Site} (hx : x ∈ box R)
    (P N : Tuple d R k) :
    entry β (relabel (x + ·) p) (embed hx P) (embed hx N) = entry β p P N := by
  simp only [entry, charge, leg_embed, ← map_div, cov_cosine, ← map_mul, shifted hβ]

theorem translated (hβ : 0 ≤ β) (p : XY.Charge Site) (d k : ℕ) {x : Site} (hx : x ∈ box R) :
    cov (XY.freeState β) (uniform d R k) (cosine p) ≤
      cov (XY.freeState β) (uniform (d+1) R k) (cosine (relabel (x + ·) p)) := by
  rw [uniform_cov, uniform_cov]
  apply mul_le_mul_of_nonneg_left _ (by unfold factor; positivity)
  refine Finset.sum_le_sum_of_injOn (embed hx) (fun _ _ _ _ e => injective hx e)
    (fun _ _ => Finset.mem_univ _) (fun P _ => ?_) (fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => entry_nonneg hβ _ _ _)
  exact Finset.sum_le_sum_of_injOn (embed hx) (fun _ _ _ _ e => injective hx e)
    (fun _ _ => Finset.mem_univ _) (fun N _ => (entry_embed hβ p hx P N).symm.le)
    (fun _ _ _ => entry_nonneg hβ _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window
end
