module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum.Assembly

/-! Transfer a measured, nonzero Ward charge to the canonical stress
unit at separated points and on arbitrary overlapping magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory Scaling QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {n : ℕ}

namespace Shear

theorem rescale_splitDensity (q : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ)
    (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (h : ℝ) :
    splitDensity (rescale q G) Δ (B / q) f A h =
      fun p => q * splitDensity G Δ B f A h p := by
  funext p
  simp only [splitDensity, spinTestDensity, rescale_splitStress, wordScale_spin, mul_one,
    Finset.mul_sum, mul_assoc]

theorem rescale_single (q : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (A : Tensor)
    (l : Fin n → Fin 2) (x : Point 2) (y : Config 2 n) :
    rescale q G (n + 1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y) =
      q * G (n + 1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y) := by
  rw [rescale]
  erw [wordScale_cons_tensor, wordScale_spin, mul_one]

theorem rescale_spinTestDensity (q : ℝ) (G : ScalarStressKernel 2 (Fin 2))
    (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) :
    (spinTestDensity f fun x l y =>
      rescale q G (n + 1) (Fin.cons (.inr (A x)) (.inl ∘ l)) (Fin.cons x y)) =
      fun p => q * (spinTestDensity f fun x l y =>
        G (n + 1) (Fin.cons (.inr (A x)) (.inl ∘ l)) (Fin.cons x y)) p := by
  funext p
  simp only [spinTestDensity, rescale_single, Finset.mul_sum, mul_assoc]

/-- No integrability assumption on coincident tensor products is used. -/
theorem rescale_insertion (q : ℝ) (hi : IsStressInsertion G Δ B T) :
    IsStressInsertion (rescale q G) Δ (B / q) (q • T) where
  limit m f hf A hA := by
    obtain ⟨hi', ht⟩ := hi.limit m f hf A hA
    change (∀ᶠ h in 𝓝[>] 0, Integrable (splitDensity (rescale q G) Δ (B / q) f A h)) ∧
      Tendsto (fun h => ∫ p, splitDensity (rescale q G) Δ (B / q) f A h p)
        (𝓝[>] 0) (𝓝 (q * T m f A))
    simp only [rescale_splitDensity, integral_const_mul]
    exact ⟨hi'.mono fun h hh => hh.const_mul q, ht.const_mul q⟩
  separated m f hf A hA hd := by
    obtain ⟨hi', ht⟩ := hi.separated m f hf A hA hd
    dsimp only
    rw [rescale_spinTestDensity, integral_const_mul]
    exact ⟨hi'.const_mul q, congrArg (q * ·) ht⟩
  traceless m f hf g hg := by
    simp only [Pi.smul_apply, hi.traceless m f hf g hg, smul_zero]

theorem rescale_small {q : ℝ} (hq : q ≠ 0) (ht : WardSmallInsertion Δ T) :
    WardSmallInsertion Δ (q • T) := by
  intro m f hf v hv i j hij L hL
  obtain ⟨C, hC, hs⟩ := ht m f hf v hv i j hij L hL
  refine ⟨|q| * C, mul_pos (abs_pos.mpr hq) hC, ?_⟩
  filter_upwards [hs] with d hd x g k hg hk
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hd x g k hg hk) (abs_nonneg q)

end Shear

/-- Any common, nonzero translation charge can be normalized once for
all stress insertions. The original two real magnetic units are retained. -/
theorem tensor_of_charge (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ m (l : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ l) x = K m l x)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (hi : IsStressInsertion G Δ B T) {q : ℝ} (hq : q ≠ 0)
    (hw : ∀ m (f : Fin m → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
      ∀ v : Fin 3 → RealTest, (∀ i, HasCompactSupport ⇑(v i)) →
        T m f (strain v) = q * wardResponse μ Δ v f) :
    IsConformalStressTensor μ K Δ (B * q) (Shear.rescale q⁻¹ G) (q⁻¹ • T) := by
  rw [← div_inv_eq_mul]
  apply tensor_of_splitting h _ (Shear.rescale_conformal q⁻¹ hc)
    (Shear.rescale_splitting q⁻¹ hs) (Shear.rescale_insertion q⁻¹ hi)
  · apply ward_iff_response.mpr
    intro m f hf v hv
    change q⁻¹ * T m f (strain v) = _
    rw [hw m f hf v hv, inv_mul_cancel_left₀ hq]
  · intro m l x hx
    rw [Shear.rescale_spin, hm m l x hx]

/-- It suffices to measure the charge on disjoint windows. The local
two-window bound at the original stress unit removes all overlap cutoffs. -/
theorem tensor_of_separated_charge (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ m (l : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ l) x = K m l x)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (hi : IsStressInsertion G Δ B T) {q : ℝ} (hq : q ≠ 0)
    (hw : ∀ m (f : Fin m → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
      (Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) →
      ∀ v : Fin 3 → RealTest, (∀ i, HasCompactSupport ⇑(v i)) →
        T m f (strain v) = q * wardResponse μ Δ v f)
    (hsmall : WardSmallInsertion Δ T) :
    IsConformalStressTensor μ K Δ (B * q) (Shear.rescale q⁻¹ G) (q⁻¹ • T) := by
  rw [← div_inv_eq_mul]
  have hi' := Shear.rescale_insertion q⁻¹ hi
  have hw' : WardSeparated μ Δ (q⁻¹ • T) := by
    intro m f hf hd v hv
    change q⁻¹ * T m f (strain v) = _
    rw [hw m f hf hd v hv, inv_mul_cancel_left₀ hq]
  exact tensor_of_splitting h (fun m l x hx => (Shear.rescale_spin _ _ l x).trans (hm m l x hx))
    (Shear.rescale_conformal q⁻¹ hc) (Shear.rescale_splitting q⁻¹ hs) hi'
    (ward_of_contact_bound h hi' hw' (Shear.rescale_small (inv_ne_zero hq) hsmall))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
