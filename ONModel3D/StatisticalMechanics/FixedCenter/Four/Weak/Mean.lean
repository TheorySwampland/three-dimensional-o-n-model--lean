module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Turn

/-! The common-rotation variation has zero integral under any invariant spin
action. In particular this applies to the pendant model with two strong coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak

open MeasureTheory LeeYang Moderate
open LayerBridge.Capacity (Changes turn turn_other)

variable {N : ℕ+} {T I : Type} [Fintype T] {a b c d : Fin N}

theorem continuous_variation (S : Finset T) (ℓ : T → I) (b c d : Fin N)
    (w : T → ℝ) (i : S) (ξ : S → ℝ) :
    Continuous (variation S ℓ b c d w i ξ) := by
  have hf := (probe_amplitude S ℓ b c w i).cont ξ
  exact (continuous_finsetSum _ fun (j : S) _ =>
    (continuous_const.sub (continuous_axis_apply ℓ c j)).mul
      ((probe_pair S ℓ b c d w i j).cont ξ)).sub
        ((continuous_axis_apply ℓ c i).mul hf)

theorem integral_variation [Fintype I] {H : (I → Spin N) → ℝ}
    (hH : Continuous H) (ht : Changes d c (fun _ => 1) H (fun _ => 0))
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (S : Finset T) (ℓ : T → I) (w : T → ℝ) (i : S) (ξ : S → ℝ) :
    ∫ σ, variation S ℓ b c d w i ξ σ ∂Record.law H = 0 := by
  have hf : Continuous fun σ => amplitude S ℓ b c w i ξ σ * axis ℓ d σ i :=
    ((probe_amplitude S ℓ b c w i).cont ξ).mul (continuous_axis_apply ℓ d i)
  have h := LayerBridge.Capacity.variation hH continuous_const hf
    (continuous_variation S ℓ b c d w i ξ) ht (changes_probe ℓ hbc hbd hcd S w i ξ)
  rw [← Record.mean_eq_integral]
  simpa only [mul_zero, LayerBridge.Capacity.mean_const hH, neg_zero] using h

variable [AddCommGroup T]

theorem changes_pendant (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (β : ℝ) (p : Site →+ T) (s h : ℝ) :
    Changes d c (fun _ => 1) (pendantAction β p a b s h) (fun _ => 0) := by
  intro t σ
  have he := LayerBridge.Capacity.changes_exchange Moderate.source (sink p) (strength β)
    d c (fun _ => 1) t σ
  have hf := hasDerivAt_const t (h * ∑ x, (σ (Sum.inr x)).val a)
  have hg := hasDerivAt_const t (s * ∑ x, planar a b (σ (Sum.inr x)))
  simpa only [pendantAction, planar, turn_other had hac, turn_other hbd hbc,
    LayerBridge.Capacity.current, sub_self, mul_zero, zero_mul, Finset.sum_const_zero,
    neg_zero, add_zero] using (he.fun_add hf).fun_add hg

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak
end
