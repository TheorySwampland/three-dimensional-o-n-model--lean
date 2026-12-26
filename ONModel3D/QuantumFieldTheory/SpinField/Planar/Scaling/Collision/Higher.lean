module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal

/-! Vanishing of the double collision implies vanishing at every higher
charge. The removal inequality is used with repeated windows first.
Positivity then bounds every mixed choice by the power of the sum,
without comparing the rates at which the individual windows shrink. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {k : ℕ}

private theorem windows_repeated {f : RealTest} (hf : Window f) (k : ℕ) :
    Windows (List.replicate k f) :=
  List.forall_mem_replicate.mpr (.inr hf)

private theorem windows_family {f : Fin k → RealTest} (hf : ∀ i, Window (f i)) :
    Windows (List.ofFn f) := by
  intro u hu
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
  exact hf i

private theorem Input.tendsto_zero_of_bound (h : Input ν S z μ Δ)
    {p n : ℕ → List RealTest} (hp : ∀ j, Windows (p j)) (hn : ∀ j, Windows (n j))
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hb : ∀ j, (moment μ (p j) (n j)).re ≤ v j) :
    Tendsto (fun j => moment μ (p j) (n j)) atTop (𝓝 0) := by
  have hr := squeeze_zero (fun j => h.moment_nonneg (hp j) (hn j)) hb hv
  rw [← Complex.ofReal_zero]
  exact hr.ofReal.congr fun j => (h.moment_real (hp j) (hn j)).symm

/-- Each possible negative partner has the same weight when the windows
are repeated, giving exactly one factor of the number of negative legs. -/
theorem Input.replicate_bound (h : Input ν S z μ Δ) {f g : RealTest}
    (hf : Window f) (hg : Window g) (k : ℕ) :
    (moment μ (List.replicate (k+1) f) (List.replicate (k+1) g)).re ≤
      ((k+1 : ℕ) : ℝ) * ((moment μ [f] [g]).re *
        (moment μ (List.replicate k f) (List.replicate k g)).re) := by
  rw [List.replicate_succ (a := f)]
  refine (h.moment_remove hf (windows_repeated hf k) (windows_repeated hg (k+1))).trans_eq ?_
  have he (j : Fin (List.replicate (k+1) g).length) :
      (List.replicate (k+1) g).eraseIdx j.val = List.replicate k g := by
    have hj : j.val < k+1 := by simpa only [List.length_replicate] using j.isLt
    rw [List.eraseIdx_replicate, ite_eq_left hj, Nat.add_sub_cancel]
  simp only [List.get_eq_getElem, List.getElem_replicate, he, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, List.length_replicate, nsmul_eq_mul]

theorem Input.repeated_vanishing (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ)
    (hd : DoubleCollision μ) {x y : Point 2} (hxy : x ≠ y) {f g : ℕ → RealTest}
    (hf : Concentrates f x) (hg : Concentrates g y) (hk : 2 ≤ k) :
    Tendsto (fun j => moment μ (List.replicate k (f j)) (List.replicate k (g j)))
      atTop (𝓝 0) := by
  induction k, hk using Nat.le_induction with
  | base => exact hd x y hxy f g hf hg
  | succ k _ ih =>
    have ht := (Complex.continuous_re.tendsto _).comp (pair_tendsto_of_concentrates hu hxy hf hg)
    have hs := (Complex.continuous_re.tendsto _).comp ih
    have hv := (ht.mul hs).const_mul ((k+1 : ℕ) : ℝ)
    rw [Complex.zero_re, mul_zero, mul_zero] at hv
    exact h.tendsto_zero_of_bound (fun j => windows_repeated (hf.window j) _)
      (fun j => windows_repeated (hg.window j) _) hv
      (fun j => h.replicate_bound (hf.window j) (hg.window j) k)

/-- Keep the identity labeling in a sum over all ordered choices of
positive and negative windows. -/
theorem Input.mixed_le_sum (h : Input ν S z μ Δ) {f g : Fin k → RealTest}
    (hf : ∀ i, Window (f i)) (hg : ∀ i, Window (g i)) :
    (moment μ (List.ofFn f) (List.ofFn g)).re ≤
      (moment μ (List.replicate k (∑ i, f i)) (List.replicate k (∑ i, g i))).re := by
  rw [moment_replicate_sum (hasProducts_limit h.limit)]
  simp only [Complex.re_sum]
  have hh (σ τ : Fin k → Fin k) :
      0 ≤ (moment μ (List.ofFn (f ∘ σ)) (List.ofFn (g ∘ τ))).re :=
    h.moment_nonneg (windows_family (fun i => hf (σ i))) (windows_family (fun i => hg (τ i)))
  refine le_trans ?_ (Finset.single_le_sum (fun σ _ => Finset.sum_nonneg
    (fun τ _ => hh σ τ)) (Finset.mem_univ (id : Fin k → Fin k)))
  exact Finset.single_le_sum (fun τ _ => hh id τ) (Finset.mem_univ (id : Fin k → Fin k))

/-- The two groups may use arbitrary normalized windows and unrelated
shrinking scales. The field law is fixed before taking these limits. -/
theorem Input.vanishing_of_double (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ)
    (hd : DoubleCollision μ) : VanishingCollisions μ := by
  intro k hk x y hxy f g hf hg
  have hp : 0 < k := lt_of_lt_of_le (by decide) hk
  have hv := h.repeated_vanishing hu hd hxy (concentrates_meanWindow hp hf)
    (concentrates_meanWindow hp hg) hk
  have hs : Tendsto (fun j => moment μ (List.replicate k (∑ i, f i j))
      (List.replicate k (∑ i, g i j))) atTop (𝓝 0) := by
    have ht := hv.const_mul (((k : ℝ) : ℂ) ^ (k + k))
    rw [mul_zero] at ht
    refine ht.congr fun j => ?_
    rw [← moment_replicate_smul]
    simp only [meanWindow, smul_inv_smul₀ (show (k : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne')]
  have ht := (Complex.continuous_re.tendsto _).comp hs
  rw [Complex.zero_re] at ht
  have hm := h.tendsto_zero_of_bound (p := fun j => List.ofFn fun i => f i j)
    (n := fun j => List.ofFn fun i => g i j)
    (fun j => windows_family (fun i => (hf i).window j))
    (fun j => windows_family (fun i => (hg i).window j)) ht
    (fun j => h.mixed_le_sum (fun i => (hf i).window j) (fun i => (hg i).window j))
  exact hm.congr fun _ => moment_ofFn μ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
