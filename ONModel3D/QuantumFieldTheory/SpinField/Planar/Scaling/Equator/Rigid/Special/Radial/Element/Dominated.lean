module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Convergence for moving points gives a uniform bound on the compact
product of the test supports. This also bounds the integrals over the cells. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Filter MeasureTheory NonGaussian Set QFTInfra.Foundation
open Collision (rounded tendsto_rounded)
open scoped Topology

private theorem uniform_bound {X Y : Type*} [MetricSpace X] {K : Set X} (hk : IsCompact K)
    (p : ℕ → Y → X) {F : ℕ → Y → ℝ} {G : X → ℝ}
    (h : ∀ x ∈ K, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ y : ℕ → Y,
      Tendsto (fun i => p (φ i) (y i)) atTop (𝓝 x) → Tendsto (fun i => F (φ i) (y i)) atTop (𝓝 (G x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ y, p i y ∈ K → ‖F i y‖ ≤ C := by
  by_contra hn
  have hs (n : ℕ) : ∃ i : ℕ, n ≤ i ∧ ∃ y, p i y ∈ K ∧ (n : ℝ) < ‖F i y‖ := by
    by_contra! hh
    exact hn ⟨n, n.cast_nonneg, eventually_atTop.mpr ⟨n, hh⟩⟩
  choose φ hφ y hy he using hs
  obtain ⟨x, hx, k, hk', hl⟩ := hk.tendsto_subseq (x := fun i => p (φ i) (y i)) hy
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hd := h x hx (φ ∘ k) (ht.comp hk'.tendsto_atTop) (y ∘ k) hl
  have hu : Tendsto (fun i => (k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk'.tendsto_atTop
  obtain ⟨j, h₁, h₂⟩ := ((hd.norm.eventually_lt_const (lt_add_one _)).and
    (hu.eventually_ge_atTop (‖G x‖ + 1))).exists
  exact (he (k j)).not_ge (h₁.le.trans h₂)

variable {n : ℕ} {a : ℕ → Spacing} {f : Fin n → RealTest}

private theorem support_of_ne {x : Config 2 n} (hx : (∏ j, f j (x j)) ≠ 0) : x ∈ boxOf f :=
  fun j _ => subset_tsupport _ (fun he => hx (Finset.prod_eq_zero (Finset.mem_univ j) he))

theorem integral_limit (ha : Vanishing a) (hf : ∀ j, HasCompactSupport ⇑(f j))
    {F : ℕ → Config 2 n → ℝ} {G : Config 2 n → ℝ}
    (hm : ∀ᶠ i in atTop, Integrable (fun x => Thermal.Reheat.Integral.tests (a i) f x * F i x))
    (h : ∀ x ∈ boxOf f, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ y : ℕ → Config 2 n,
      Tendsto (fun i => rounded (a (φ i)) ∘ y i) atTop (𝓝 x) →
      Tendsto (fun i => F (φ i) (y i)) atTop (𝓝 (G x))) :
    Integrable (fun x => (∏ j, f j (x j)) * G x) ∧
      Tendsto (fun i => ∫ x, Thermal.Reheat.Integral.tests (a i) f x * F i x)
        atTop (𝓝 (∫ x, (∏ j, f j (x j)) * G x)) := by
  let R (i : ℕ) (x : Config 2 n) := rounded (a i) ∘ x
  let P (i : ℕ) (x : Config 2 n) := Thermal.Reheat.Integral.tests (a i) f x * F i x
  have hr (x : Config 2 n) : Tendsto (fun i => R i x) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun j => (tendsto_rounded (x j)).comp (Ratio.tendsto_atBot_of_vanishing ha)
  have ht (x : Config 2 n) : Tendsto (fun i => P i x) atTop (𝓝 ((∏ j, f j (x j)) * G x)) := by
    by_cases hx : x ∈ boxOf f
    · refine Tendsto.mul ?_ (h x hx id tendsto_id (fun _ => x) (hr x))
      exact tendsto_finsetProd Finset.univ fun j _ =>
        ((f j).continuous.tendsto _).comp (tendsto_pi_nhds.mp (hr x) j)
    have he : (∏ j, f j (x j)) = 0 := not_ne_iff.mp fun he => hx (support_of_ne he)
    rw [he, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hr x).eventually ((compact_boxOf hf).isClosed.isOpen_compl.mem_nhds hx)] with i hi
    have he' : Thermal.Reheat.Integral.tests (a i) f x = 0 := not_ne_iff.mp fun he =>
      hi (support_of_ne (f := f) (x := R i x) he)
    unfold P
    rw [he', zero_mul]
  obtain ⟨C, hC, hb⟩ := uniform_bound (compact_boxOf hf) R h
  obtain ⟨K, B, hK, _, hB₀, hB⟩ := Thermal.Reheat.Integral.compact hf
  let L := Thermal.Reheat.Integral.box K n
  have hL : IsCompact L := isCompact_univ_pi fun _ => hK
  let D := L.indicator (fun _ => B*C)
  have hi : Integrable D :=
    (integrable_indicator_iff hL.measurableSet).mpr (integrableOn_const hL.measure_lt_top.ne)
  have hd : ∀ᶠ i in atTop, ∀ x, ‖P i x‖ ≤ D x := by
    filter_upwards [ha.eventually_le_const zero_lt_one, hb] with i hi' hb' x
    by_cases hx : Thermal.Reheat.Integral.tests (a i) f x = 0
    · have hp : 0 ≤ B*C := mul_nonneg hB₀ hC
      unfold P
      rw [hx, zero_mul, norm_zero]
      exact indicator_nonneg (fun _ _ => hp) _
    unfold P
    rw [norm_mul, Real.norm_eq_abs, show D x = B*C from indicator_of_mem ((hB _ hi' x).2 hx) _]
    exact mul_le_mul (hB _ hi' x).1 (hb' x (support_of_ne (f := f) (x := R i x) hx))
      (norm_nonneg _) hB₀
  have hmeas : ∀ᶠ i in atTop, AEStronglyMeasurable (P i) volume := hm.mono fun _ h => h.aestronglyMeasurable
  refine ⟨?_, tendsto_integral_filter_of_dominated_convergence D hmeas
    (hd.mono fun _ h => .of_forall h) hi (.of_forall ht)⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp hmeas
  have hu : Tendsto (fun j : ℕ => j+k) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j k) tendsto_id
  refine hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop (f := fun j => P (j+k))
    (fun j => hk _ (Nat.le_add_left _ _)) (.of_forall fun x => (ht x).comp hu)) ?_
  exact .of_forall fun x => le_of_tendsto (ht x).norm (hd.mono fun _ h => h x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
