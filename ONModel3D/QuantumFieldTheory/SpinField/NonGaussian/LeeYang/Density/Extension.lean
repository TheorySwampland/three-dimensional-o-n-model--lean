module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Extend the polarized identity of os/gaussian.md to real Schwartz tests.
A smooth cutoff supplies the two nonnegative summands for each compactly
supported test. The product topology then handles all slots together. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang

open Critical QFTInfra.Foundation

/-- Both nonnegative terms can be chosen smooth and compactly supported. -/
theorem compact_sub_nonneg_compact (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ g h : RealTest, HasCompactSupport ⇑g ∧ HasCompactSupport ⇑h ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, 0 ≤ h x) ∧ f = g - h := by
  obtain ⟨r,hr⟩ := hf.isBounded.exists_norm_le
  let b : ContDiffBump (0 : Point 2) :=
    ⟨|r| + 1, |r| + 1 + 1, add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one, lt_add_one _⟩
  let C := SchwartzMap.seminorm ℝ 0 0 f
  let h : RealTest := C • b.hasCompactSupport.toSchwartzMap b.contDiff
  have hh : HasCompactSupport ⇑h :=
    b.hasCompactSupport.smul_left (f := fun _ => C)
  have hn (x : Point 2) : 0 ≤ h x :=
    mul_nonneg ((norm_nonneg _).trans (SchwartzMap.norm_le_seminorm ℝ f x)) b.nonneg
  refine ⟨f + h, h, hf.add hh, hh, fun x => ?_, hn, (add_sub_cancel_right f h).symm⟩
  change 0 ≤ f x + h x
  by_cases hx : f x = 0
  · rw [hx, zero_add]
    exact hn x
  have hb : b x = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hr x (subset_tsupport _ hx)).trans ((le_abs_self r).trans (lt_add_one _).le)
  change 0 ≤ f x + C * b x
  rw [hb, mul_one, ← neg_le_iff_add_nonneg']
  exact (neg_le_abs _).trans (SchwartzMap.norm_le_seminorm ℝ f x)

/-- A compactly supported signed test is a difference of nonnegative tests. -/
theorem compact_sub_nonneg (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ g h : RealTest, (∀ x, 0 ≤ g x) ∧ (∀ x, 0 ≤ h x) ∧ f = g - h := by
  obtain ⟨g,h,_,_,hg,hh,he⟩ := compact_sub_nonneg_compact f hf
  exact ⟨g,h,hg,hh,he⟩

/-- It suffices to test a continuous multilinear form on nonnegative
compactly supported functions, with no disjointness condition. -/
theorem multilinear_eq_zero_of_compact_nonneg {n : ℕ}
    (P : (Fin n → RealTest) →ₘₗ[ℝ] ℝ) (hc : Continuous P)
    (h : ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
      (∀ i x, 0 ≤ f i x) → P f = 0)
    (f : Fin n → RealTest) : P f = 0 := by
  have hs (s : Finset (Fin n)) (g : Fin n → RealTest)
      (hg : ∀ i, HasCompactSupport ⇑(g i)) (hp : ∀ i ∉ s, ∀ x, 0 ≤ g i x) : P g = 0 := by
    induction s using Finset.induction_on generalizing g with
    | empty => exact h g hg (fun i => hp i (Finset.notMem_empty _))
    | @insert i s _ ih =>
      have hu (u : RealTest) (hsu : HasCompactSupport ⇑u) (hpu : ∀ x, 0 ≤ u x) :
          P (Function.update g i u) = 0 := by
        apply ih
        · intro j
          by_cases hj : j = i
          · subst j
            rwa [Function.update_self]
          rw [Function.update_of_ne hj]
          exact hg j
        · intro j hj
          by_cases hji : j = i
          · subst j
            rwa [Function.update_self]
          rw [Function.update_of_ne hji]
          exact hp j (by simp [hji, hj])
      obtain ⟨u,v,hsu,hsv,hpu,hpv,he⟩ := compact_sub_nonneg_compact (g i) (hg i)
      have hv := P.map_update_sub g i u v
      rwa [← he, Function.update_eq_self, hu u hsu hpu, hu v hsv hpv, sub_zero] at hv
  have hd := dense_pi (α := fun _ : Fin n => RealTest)
    (s := fun _ => {g : RealTest | HasCompactSupport ⇑g})
    Set.univ (fun _ _ => SchwartzMap.dense_hasCompactSupport)
  exact hd.induction (P := fun g => P g = 0)
    (fun g hg => hs Finset.univ g (fun i => hg i (Set.mem_univ _)) (by simp))
    (isClosed_eq hc continuous_const) f

/-- A continuous multilinear identity on the nonnegative cone holds for
every real Schwartz tuple, including repeated tests and the empty tuple. -/
theorem multilinear_eq_zero_of_nonneg {n : ℕ}
    (P : (Fin n → RealTest) →ₘₗ[ℝ] ℝ) (hc : Continuous P)
    (h : ∀ f, (∀ i x, 0 ≤ f i x) → P f = 0)
    (f : Fin n → RealTest) : P f = 0 :=
  multilinear_eq_zero_of_compact_nonneg P hc (fun g _ => h g) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang
