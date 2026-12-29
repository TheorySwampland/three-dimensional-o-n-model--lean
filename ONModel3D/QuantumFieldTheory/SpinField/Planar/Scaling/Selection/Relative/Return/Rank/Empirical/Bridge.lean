module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Removing high values from the two adjacent kernels loses
at most the sum of their individual masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open MeasureTheory
open Recovery.Block.Compact (continuous_mean compact_integrable)

variable {U V W : Type}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [BorelSpace U] [BorelSpace V] [BorelSpace W]
    [CompactSpace U] [CompactSpace V] [CompactSpace W]
    [T2Space U] [T2Space V] [T2Space W]
    [SecondCountableTopology U] [SecondCountableTopology V] [SecondCountableTopology W]

variable (α : Measure U) (β : Measure V) (γ : Measure W)
    [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure γ]

def bridge (q : V → ℝ) (A : U × V → ℝ) (B : W × V → ℝ) (x : U × W) :=
  ∫ v, q v * (A (x.1,v)*B (x.2,v)) ∂β

def cut (M : ℝ) {D : Type} (f : D → ℝ) (x : D) := min (f x) M

omit [MeasurableSpace U] [MeasurableSpace W] [BorelSpace U] [BorelSpace W]
  [T2Space V] [SecondCountableTopology V] in
theorem continuous_bridge {q : V → ℝ} {A : U × V → ℝ} {B : W × V → ℝ}
    (hq : Continuous q) (hA : Continuous A) (hB : Continuous B) :
    Continuous (bridge β q A B) :=
  continuous_mean ((hq.comp continuous_snd).mul
    ((hA.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (hB.comp (continuous_fst.snd.prodMk continuous_snd))))

omit [T2Space U] [T2Space V] [T2Space W] in
theorem integrate_bridge {p : U → ℝ} {q : V → ℝ} {r : W → ℝ}
    {A : U × V → ℝ} {B : W × V → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hr : Continuous r) (hA : Continuous A) (hB : Continuous B) :
    (∫ x, p x.1*r x.2 * bridge β q A B x ∂α.prod γ) =
      ∫ v, q v*((∫ u, p u*A (u,v) ∂α)*(∫ w, r w*B (w,v) ∂γ)) ∂β := by
  let F (x : U × W) (v : V) := q v*((p x.1*A (x.1,v))*(r x.2*B (x.2,v)))
  have hF : Continuous (Function.uncurry F) :=
    (hq.comp continuous_snd).mul
      (((hp.comp continuous_fst.fst).mul (hA.comp (continuous_fst.fst.prodMk continuous_snd))).mul
        ((hr.comp continuous_fst.snd).mul (hB.comp (continuous_fst.snd.prodMk continuous_snd))))
  have hs (x : U × W) : p x.1*r x.2*bridge β q A B x = ∫ v, F x v ∂β := by
    rw [bridge,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => by unfold F; ring)
  simp_rw [hs]
  rw [integral_integral_swap (compact_integrable hF)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only [F]
  rw [integral_const_mul]
  exact congrArg (fun a : ℝ => q v*a)
    (integral_prod_mul (fun u => p u*A (u,v)) (fun w => r w*B (w,v)))

omit [T2Space V] in
theorem bridge_cut_error {p : U → ℝ} {q : V → ℝ} {r : W → ℝ}
    {A : U × V → ℝ} {B : W × V → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hr : Continuous r) (hA : Continuous A) (hB : Continuous B)
    (hp₀ : ∀ u, 0 ≤ p u) (hq₀ : ∀ v, 0 ≤ q v) (hr₀ : ∀ w, 0 ≤ r w)
    (hA₀ : ∀ x, 0 ≤ A x) (hB₀ : ∀ x, 0 ≤ B x)
    (ha : ∀ v, (∫ u, p u*A (u,v) ∂α) = 1)
    (hb : ∀ v, (∫ w, r w*B (w,v) ∂γ) = 1)
    {M : ℝ} (hM : 0 ≤ M) :
    (∫ x, p x.1*r x.2 * |bridge β q A B x - bridge β q (cut M A) (cut M B) x| ∂α.prod γ) ≤
      (∫ v, q v*(∫ u, p u*(A (u,v)-cut M A (u,v)) ∂α) ∂β) +
        (∫ v, q v*(∫ w, r w*(B (w,v)-cut M B (w,v)) ∂γ) ∂β) := by
  have hAc : Continuous (cut M A) := hA.min continuous_const
  have hBc : Continuous (cut M B) := hB.min continuous_const
  let D₁ := A-cut M A
  let D₂ := B-cut M B
  have hD₁ : Continuous D₁ := hA.sub hAc
  have hD₂ : Continuous D₂ := hB.sub hBc
  have hpoint (x : U × W) :
      |bridge β q A B x - bridge β q (cut M A) (cut M B) x| ≤
        bridge β q D₁ B x + bridge β q A D₂ x := by
    have step (v : V) :
        0 ≤ q v*(A (x.1,v)*B (x.2,v) - cut M A (x.1,v)*cut M B (x.2,v)) ∧
        q v*(A (x.1,v)*B (x.2,v) - cut M A (x.1,v)*cut M B (x.2,v)) ≤
          q v*(D₁ (x.1,v)*B (x.2,v)) + q v*(A (x.1,v)*D₂ (x.2,v)) := by
      have a : cut M A (x.1,v) ≤ A (x.1,v) := min_le_left _ _
      have b : cut M B (x.2,v) ≤ B (x.2,v) := min_le_left _ _
      have ha0 : 0 ≤ cut M A (x.1,v) := le_min (hA₀ _) hM
      have hb0 : 0 ≤ cut M B (x.2,v) := le_min (hB₀ _) hM
      refine ⟨mul_nonneg (hq₀ v) (sub_nonneg.mpr (mul_le_mul a b hb0 (hA₀ _))),?_⟩
      have he := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr b)
      unfold D₁ D₂
      simp only [Pi.sub_apply]
      nlinarith only [mul_le_mul_of_nonneg_left he (hq₀ v)]
    have hi {P : U × V → ℝ} {Q : W × V → ℝ} (hP : Continuous P) (hQ : Continuous Q) :
        Integrable (fun v => q v * (P (x.1,v)*Q (x.2,v))) β :=
      compact_integrable (hq.mul
        ((hP.comp (continuous_const.prodMk continuous_id)).mul
          (hQ.comp (continuous_const.prodMk continuous_id))))
    unfold bridge
    rw [← integral_sub (hi hA hB) (hi hAc hBc),← integral_add (hi hD₁ hB) (hi hA hD₂)]
    have he : (fun v => q v*(A (x.1,v)*B (x.2,v)) -
        q v*(cut M A (x.1,v)*cut M B (x.2,v))) =
        fun v => q v*(A (x.1,v)*B (x.2,v) - cut M A (x.1,v)*cut M B (x.2,v)) := by
      ext v
      rw [mul_sub]
    rw [he,abs_of_nonneg (integral_nonneg fun v => (step v).1)]
    exact integral_mono_of_nonneg (.of_forall fun v => (step v).1)
      ((hi hD₁ hB).add (hi hA hD₂)) (.of_forall fun v => (step v).2)
  have hw := (hp.comp continuous_fst).mul (hr.comp continuous_snd)
  have hL := compact_integrable (μ := α.prod γ) (hw.mul
    ((continuous_bridge β hq hA hB).sub (continuous_bridge β hq hAc hBc)).abs)
  have hR₁ : Integrable (fun x => p x.1*r x.2*bridge β q D₁ B x) (α.prod γ) :=
    compact_integrable (hw.mul (continuous_bridge β hq hD₁ hB))
  have hR₂ : Integrable (fun x => p x.1*r x.2*bridge β q A D₂ x) (α.prod γ) :=
    compact_integrable (hw.mul (continuous_bridge β hq hA hD₂))
  calc
    _ ≤ ∫ x, p x.1*r x.2*bridge β q D₁ B x + p x.1*r x.2*bridge β q A D₂ x ∂α.prod γ :=
      integral_mono hL (hR₁.add hR₂) fun x => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hpoint x) (mul_nonneg (hp₀ _) (hr₀ _))
    _ = _ := by
      rw [integral_add hR₁ hR₂,integrate_bridge α β γ hp hq hr hD₁ hB,
        integrate_bridge α β γ hp hq hr hA hD₂]
      simp only [ha,hb,mul_one,one_mul,D₁,D₂,Pi.sub_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
