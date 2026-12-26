module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Shape
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher.Pair

/-! The covariance tends to one at unit separation as both widths
shrink. A common cutoff applies without comparing the two widths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open Critical Critical.Interaction Scaling Scaling.Collision Filter QFTInfra.Foundation
open scoped Topology

theorem uniform_widths {P : Spacing → Spacing → Prop}
    (h : ∀ u v : ℕ → Spacing, Tendsto (fun n => (u n).val) atTop (𝓝 0) →
      Tendsto (fun n => (v n).val) atTop (𝓝 0) → ∀ᶠ n in atTop, P (u n) (v n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : Spacing, u.val ≤ δ → v.val ≤ δ → P u v := by
  by_contra! hbad
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u v hu hv he using fun n => hbad (r n) (by unfold r; positivity)
  obtain ⟨n,hn⟩ := (h u v (squeeze_zero (fun n => (u n).property.le) hu hr)
    (squeeze_zero (fun n => (v n).property.le) hv hr)).exists
  exact he n hn

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem pairing_real (hu : UnitCovariance μ Δ) (f g : RealTest) :
    (pairing μ f g).im = 0 := by
  rw [pairing_eq, moment_singleton, (hu g f).2, Complex.ofReal_im]

theorem pairing_bound (h : Magnetic ν S z μ Δ) {x y : Point 2} (hxy : radius (x-y) = 1)
    {f g : Fin 2 → RealTest} (hf : IsProbabilityTest (f 0)) (hg : IsProbabilityTest (g 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : Spacing, u.val ≤ δ → v.val ≤ δ →
      let G := pairing μ (localize f x u 0) (localize g y v 0)
      G.im = 0 ∧ 1/2 ≤ G.re ∧ G.re ≤ 2 := by
  have hne : y ≠ x := by
    rintro rfl
    simp [radius] at hxy
  have hk : powerKernel Δ y x = 1 := by
    have hr : radius (y-x) = radius (x-y) := by
      rw [← neg_sub x y]
      simp only [radius, Pi.neg_apply, neg_sq]
    rw [powerKernel, hr, hxy, Real.one_rpow]
  apply uniform_widths
  intro u v hu hv
  have ht := (Complex.continuous_re.tendsto _).comp
    (pair_tendsto_of_concentrates h.unit hne (localize_concentrates hg y hv)
      (localize_concentrates hf x hu))
  rw [Function.comp_def, hk, Complex.ofReal_re] at ht
  filter_upwards [ht.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),
    ht.eventually_le_const (by norm_num : (1:ℝ) < 2)] with n hlo hhi
  refine ⟨pairing_real h.unit _ _, ?_⟩
  rw [pairing_eq]
  exact ⟨hlo,hhi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
