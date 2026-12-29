module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Entropy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The reference measure for a conditional pair is the report
density times the two conditional marginal densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open MeasureTheory
open Recovery.Block.Compact (compact_integrable continuous_mean)

variable {Z U V : Type}
    [TopologicalSpace Z] [TopologicalSpace U] [TopologicalSpace V]
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace V]
    [BorelSpace Z] [BorelSpace U] [BorelSpace V]
    [CompactSpace Z] [CompactSpace U] [CompactSpace V]
    [T2Space Z] [T2Space U] [T2Space V]
    [SecondCountableTopology Z] [SecondCountableTopology U] [SecondCountableTopology V]

def weight (s : Z → ℝ) (p : Z × U → ℝ) (q : Z × V → ℝ) (x : Z × U × V) :=
  s x.1*(p (x.1,x.2.1)*q (x.1,x.2.2))

omit [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace V]
    [BorelSpace Z] [BorelSpace U] [BorelSpace V]
    [CompactSpace Z] [CompactSpace U] [CompactSpace V]
    [T2Space Z] [T2Space U] [T2Space V]
    [SecondCountableTopology Z] [SecondCountableTopology U] [SecondCountableTopology V] in
theorem continuous_weight {s : Z → ℝ} {p : Z × U → ℝ} {q : Z × V → ℝ}
    (hs : Continuous s) (hp : Continuous p) (hq : Continuous q) : Continuous (weight s p q) :=
  (hs.comp continuous_fst).mul ((hp.comp (continuous_fst.prodMk continuous_snd.fst)).mul
    (hq.comp (continuous_fst.prodMk continuous_snd.snd)))

variable (σ : Measure Z) (α : Measure U) (β : Measure V)
    [IsFiniteMeasure σ] [IsFiniteMeasure α] [IsFiniteMeasure β]

omit [T2Space Z] [T2Space U] [T2Space V] in
theorem integrate_weight {s : Z → ℝ} {p : Z × U → ℝ} {q : Z × V → ℝ} {F : Z × U × V → ℝ}
    (hs : Continuous s) (hp : Continuous p) (hq : Continuous q) (hF : Continuous F) :
    (∫ x, weight s p q x*F x ∂σ.prod (α.prod β)) =
      ∫ z, s z*(∫ v, q (z,v)*(∫ u, p (z,u)*F (z,u,v) ∂α) ∂β) ∂σ := by
  have hW := continuous_weight hs hp hq
  rw [integral_prod (fun x => weight s p q x*F x) (compact_integrable (hW.mul hF))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have he (x : U × V) : weight s p q (z,x)*F (z,x) =
      s z*(q (z,x.2)*(p (z,x.1)*F (z,x))) := by unfold weight; ring
  change (∫ x : U × V, weight s p q (z,x)*F (z,x) ∂α.prod β) = _
  simp_rw [he]
  rw [integral_const_mul]
  have hi : Continuous (fun x : U × V => q (z,x.2)*(p (z,x.1)*F (z,x))) :=
    (hq.comp (continuous_const.prodMk continuous_snd)).mul
      ((hp.comp (continuous_const.prodMk continuous_fst)).mul
        (hF.comp (continuous_const.prodMk continuous_id)))
  rw [integral_prod_symm _ (compact_integrable hi)]
  simp_rw [integral_const_mul]

def conditionalEntropy (s : Z → ℝ) (p : Z × U → ℝ) (q : Z × V → ℝ) (K : Z × U × V → ℝ) :=
  ∫ x, weight s p q x*(K x*Real.log (K x)) ∂σ.prod (α.prod β)

omit [T2Space Z] [T2Space U] [T2Space V] in
theorem weighted_trim {s : Z → ℝ} {p : Z × U → ℝ} {q : Z × V → ℝ} {K : Z × U × V → ℝ}
    (hs : Continuous s) (hp : Continuous p) (hq : Continuous q) (hK : Continuous K)
    (hs₀ : ∀ z, 0 ≤ s z) (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) (hK₀ : ∀ x, 0 ≤ K x)
    (hs₁ : (∫ z, s z ∂σ) = 1) (hp₁ : ∀ z, (∫ u, p (z,u) ∂α) = 1)
    (hq₁ : ∀ z, (∫ v, q (z,v) ∂β) = 1) {C M : ℝ} (hM : 1 < M)
    (hE : conditionalEntropy σ α β s p q K ≤ C) :
    (∫ z, s z*(∫ v, q (z,v)*(∫ u, p (z,u)*(K (z,u,v)-min (K (z,u,v)) M) ∂α) ∂β) ∂σ) ≤
      (C+1)/Real.log M := by
  have hmass : (∫ x, weight s p q x ∂σ.prod (α.prod β)) = 1 := by
    calc
      _ = ∫ x, weight s p q x*(1:ℝ) ∂σ.prod (α.prod β) := by simp only [mul_one]
      _ = _ := by
        rw [integrate_weight σ α β hs hp hq continuous_const]
        simp only [mul_one,hp₁,hq₁,hs₁]
  have he := integrate_weight σ α β hs hp hq (hK.sub (hK.min (continuous_const (y := M))))
  simp only [Pi.sub_apply] at he
  rw [← he]
  exact trim_entropy _ (continuous_weight hs hp hq) hK
    (fun x => mul_nonneg (hs₀ _) (mul_nonneg (hp₀ _) (hq₀ _))) hK₀ hmass hM hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
