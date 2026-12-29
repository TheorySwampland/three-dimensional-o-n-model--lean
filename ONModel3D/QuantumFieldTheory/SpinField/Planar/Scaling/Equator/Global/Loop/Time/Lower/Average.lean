module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Compact

/-! A uniform lower test for an integral along a single ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- An integrable upper bound off compact sets replaces any measurability
requirement on the family of moving-radius limits. -/
theorem average {U : Ultrafilter ℕ} {f : ℕ → ℝ → ℝ} {g u : ℝ → ℝ}
    (hf : ∀ n, Integrable (f n)) (hg : Integrable g) (hu : Integrable u)
    (hg' : ∀ x, 0 ≤ g x) (hu' : ∀ x, 0 ≤ u x) (hf' : ∀ n x, f n x ≤ u x)
    (hm : ∀ᵐ s, ∀ x : ℕ → ℝ, Tendsto x U (𝓝 s) → ∀ᶠ i in U, f i (x i) ≤ g (x i))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U, (∫ x, f i x) ≤ (∫ x, g x) + ε := by
  obtain ⟨K,hk,h,ht⟩ := compact_good hu hu' hm he
  filter_upwards [compact_test (P := fun i x => f i x ≤ g x) hk h] with i hi
  have h₀ : (∫ x in K, f i x) ≤ ∫ x, g x :=
    (setIntegral_mono_on (hf i).integrableOn hg.integrableOn hk.measurableSet hi).trans
      (setIntegral_le_integral hg (Eventually.of_forall hg'))
  have h₁ := setIntegral_mono_on (hf i).integrableOn hu.integrableOn
    hk.measurableSet.compl (fun s _ => hf' i s)
  rw [← integral_add_compl hk.measurableSet (hf i)]
  exact add_le_add h₀ (h₁.trans ht.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
