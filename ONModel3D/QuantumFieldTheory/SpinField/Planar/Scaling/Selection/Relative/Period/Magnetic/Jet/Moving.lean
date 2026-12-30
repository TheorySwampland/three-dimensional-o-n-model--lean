module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power

/-! Pass from constant to analytic linear tests. At every step
a nonconstant test contributes one more factor in the maximal ideal.
The recursion stops at the cutoff of the stationary algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ

open MvPowerSeries Module IsLocalRing
open UniqueCFT.Rigidity.Approx (taylor_read letter)
open Filter
open scoped Topology

variable {ι X A R : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [CommRing R] [Algebra ℝ R] {N : ℕ} {φ : MvPowerSeries ι ℝ →ₐ[ℝ] R}
    {g : A → (ι → ℝ) → X} {v : A → R}
    {L : (ι → ℝ) → X →L[ℝ] ℝ}

open Network.Flow (analytic_apply)
open UniqueCFT.Rigidity.Arc.QuotientRing (maximal_series)

omit [CompleteSpace X] [Fintype A] in
private theorem peel (hg : ∀ a, AnalyticAt ℝ (g a) 0) (hL : AnalyticAt ℝ L 0) :
    ∃ H : ι → (ι → ℝ) → X →L[ℝ] ℝ, (∀ i, AnalyticAt ℝ (H i) 0) ∧
      ∀ a, formal (fun x => L x (g a x)) = formal (L 0 ∘ g a) +
        ∑ i, formal (fun x : ι → ℝ => x i) * formal (fun x => H i x (g a x)) := by
  obtain ⟨D,hD,he,_⟩ := Direction.difference hL
  let H (i : ι) := fun x => D x (Pi.single i 1)
  have hH (i) : AnalyticAt ℝ (H i) 0 := analytic_apply hD analyticAt_const
  refine ⟨H,hH,fun a => ?_⟩
  have hx : (fun x => L x (g a x)) =ᶠ[𝓝 0]
      fun x => (L 0 ∘ g a) x + ∑ i, x i * H i x (g a x) := by
    filter_upwards [he] with x h
    have hu : x - 0 = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [h,hu,map_sum]
    simp only [_root_.add_apply,_root_.sum_apply,
      _root_.smul_apply,map_smul,smul_eq_mul,H,Function.comp_apply]
  let U (i : ι) := fun x : ι → ℝ => x i * H i x (g a x)
  have hπ (i : ι) : AnalyticAt ℝ (fun x : ι → ℝ => x i) 0 :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _
  have hU (i) : AnalyticAt ℝ (U i) 0 := (hπ i).mul (analytic_apply (hH i) (hg a))
  rw [congr hx,formal_add (((L 0).analyticAt _).comp (hg a))
    (Finset.analyticAt_fun_sum _ fun i _ => hU i),formal_sum hU]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    formal_mul (hπ i) (analytic_apply (hH i) (hg a)))

omit [CompleteSpace X] in
private theorem weighted (hg : ∀ a, AnalyticAt ℝ (g a) 0)
    (h : ∀ K : X →L[ℝ] ℝ, ∑ a, φ (formal (K ∘ g a)) * v a = 0)
    (hL : AnalyticAt ℝ L 0) (n : ℕ) (p : MvPowerSeries ι ℝ)
    (hp : ∀ q ∈ maximalIdeal (MvPowerSeries ι ℝ)^n, φ p * φ q = 0) :
    φ p * (∑ a, φ (formal (fun x => L x (g a x))) * v a) = 0 := by
  induction n generalizing L p with
  | zero =>
    have h₀ : φ p = 0 := by simpa using hp 1 (by simp)
    rw [h₀,zero_mul]
  | succ n ih =>
    obtain ⟨H,hH,he⟩ := peel hg hL
    simp only [he,map_add,map_sum,map_mul,add_mul,Finset.sum_mul,Finset.sum_add_distrib,h,
      zero_add]
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    let r := formal (fun x : ι → ℝ => x i)
    have hr : r ∈ maximalIdeal (MvPowerSeries ι ℝ) := maximal_series.mpr
      ((constant _).trans rfl)
    have hpr (q) (hq : q ∈ maximalIdeal (MvPowerSeries ι ℝ)^n) :
        φ (p*r) * φ q = 0 := by
      rw [map_mul,mul_assoc,← map_mul]
      apply hp
      rw [pow_succ']
      exact Ideal.mul_mem_mul hr hq
    simpa only [map_mul,mul_assoc,Finset.mul_sum,r] using ih (hH i) (p*r) hpr

theorem moving {Ω : Type} {C : Ω → X →L[ℝ] ℝ}
    (hC : ∀ x, (∀ c, C c x = 0) → x = 0)
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(N+1) ≤ RingHom.ker φ.toRingHom)
    (hg : ∀ a, AnalyticAt ℝ (g a) 0)
    (h : ∀ c, ∑ a, φ (formal (C c ∘ g a)) * v a = 0) (hL : AnalyticAt ℝ L 0) :
    ∑ a, φ (formal (fun x => L x (g a x))) * v a = 0 := by
  have hp (q) (hq : q ∈ maximalIdeal (MvPowerSeries ι ℝ)^(N+1)) : φ 1 * φ q = 0 := by
    rw [map_one,one_mul]
    exact hφ hq
  simpa only [map_one,one_mul] using weighted hg (separate hC hφ hg h) hL (N+1) 1 hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ
end
