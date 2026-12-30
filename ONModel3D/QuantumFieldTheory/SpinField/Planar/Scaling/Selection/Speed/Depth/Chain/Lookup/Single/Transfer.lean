module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single.Box

/-! Calibrate the original table at the exact target, change tables there,
then approach that target with the actual staircase. Only this last
precision depends on the stability constant of the new table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single

open Critical MeasureTheory Recovery.Layer.Match
open Draw (Stable variation)
open Normalize (Slot main table)
open UniqueCFT.Report (Law)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2

variable {I A : Type} [Fintype I] [Fintype A] {T : (I → ℝ) → Law A}
    {lo hi s₀ s₁ K M V η t : ℝ}

private theorem triangle {π : State} {P Q R : Ω → Law A}
    (hp : ∀ a, Continuous fun σ => (P σ).mass a)
    (hq : ∀ a, Continuous fun σ => (Q σ).mass a)
    (hr : ∀ a, Continuous fun σ => (R σ).mass a)
    (h₁ : (∫ σ, variation (P σ) (Q σ) ∂π.toMeasure) ≤ η/2)
    (h₂ : (∫ σ, variation (Q σ) (R σ) ∂π.toMeasure) ≤ η/2) :
    (∫ σ, variation (P σ) (R σ) ∂π.toMeasure) ≤ η := by
  have hi {F G : Ω → Law A} (hf : ∀ a, Continuous fun σ => (F σ).mass a)
      (hg : ∀ a, Continuous fun σ => (G σ).mass a) :
      Integrable (fun σ => variation (F σ) (G σ)) π.toMeasure :=
    (continuous_finsetSum _ fun a _ => ((hf a).sub (hg a)).abs).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine (integral_mono (hi hp hr) ((hi hp hq).add (hi hq hr))
    (fun σ => Draw.variation_triangle _ (Q σ) _)).trans ?_
  rw [integral_add' (hi hp hq) (hi hq hr)]
  exact (add_le_add h₁ h₂).trans_eq (add_halves _)

theorem transfer (J : Type) [Fintype J] (hT : Stable T K)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁)
    (ht : 0 < t) (ht' : t ≤ 1) (hV : 0 ≤ V) (hη : 0 < η)
    (h : Normalize.Choice T lo hi s₀ s₁ M (η/2/2) t) :
    ∃ H > (0:ℝ), ∃ ξ > (0:ℝ), ∀ (D : (Slot I J → ℝ) → Law A) {B : ℝ},
      Stable D B → (∀ x, ‖x‖ ≤ H → ∀ a, |(D x).mass a - (table J t T x).mass a| ≤ ξ) →
      ∃ κ > (0:ℝ), ∀ {π : State} {c s : ℝ} {X Y : Ω → Slot I J → ℝ},
        c ∈ Set.Icc lo hi → s ∈ Set.Icc s₀ s₁ → Continuous X → Continuous Y →
        (∫ σ, Normalize.power (X σ) ∂π.toMeasure) ≤ M →
        (∫ σ, (Normalize.energy (X σ)-1)^2 ∂π.toMeasure) ≤ (t^2)^2 →
        (∫ σ, ‖X σ‖^4 ∂π.toMeasure) ≤ V →
        (∀ d, (∫ σ, |Y σ d - s*X σ d| ∂π.toMeasure) ≤ κ) →
        (∫ σ, variation (D (c • Y σ)) (T (main (X σ))) ∂π.toMeasure) ≤ η := by
  have hh := hlo.trans_le hhi
  have hG := Normalize.stable J hT ht ht'
  obtain ⟨H,hH,ξ,hξ,hbox⟩ := compact_cost A
    (mul_pos hh (hs₀.trans_le hs₁)) hV (half_pos (half_pos hη))
  obtain ⟨u,hu,hm⟩ := h J
  refine ⟨H,hH,ξ,hξ,?_⟩
  intro D B hD hclose
  obtain ⟨κ,hκ,hb⟩ := Draw.precision (Slot I J) (mul_nonneg hD.nonneg hh.le) hη
  refine ⟨κ,hκ,?_⟩
  intro π c s X Y hc hs hx hy hp he hv hxy
  have hcs : |c*s| ≤ hi*s₁ := by
    rw [abs_of_pos (mul_pos (hlo.trans_le hc.1) (hs₀.trans_le hs.1))]
    exact mul_le_mul hc.2 hs.2 (hs₀.le.trans hs.1) hh.le
  have h₁ := hbox hD hG hclose hcs hx hv
  have h₂ := hm (Y := fun σ => s • X σ) hc hs hx (hx.const_smul s) hp he
    (fun _ => by simpa only [Pi.smul_apply,smul_eq_mul,sub_self,abs_zero,integral_zero] using hu.le)
  simp_rw [← mul_smul] at h₂
  have hmain : Continuous fun σ => main (X σ) :=
    continuous_pi fun _ => (continuous_apply _).comp hx
  have h₃ := triangle (fun a => (hD.continuous a).comp (hx.const_smul (c*s)))
    (fun a => (hG.continuous a).comp (hx.const_smul (c*s)))
    (fun a => (hT.continuous a).comp hmain) h₁ h₂
  exact (Normalize.transfer hT hD (hlo.le.trans hc.1) hc.2 hx hy h₃ hxy).trans
    ((add_le_add hb le_rfl).trans_eq (add_halves η))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single
