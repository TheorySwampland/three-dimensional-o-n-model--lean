module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Dominated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Action

/-! After magnetic fusion and the measured pole normalization, only the
translation charge remains in the local Ward action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open Critical.Interaction Scaling NonGaussian QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)}
    {P D : Matrix (Fin 2) (Fin 2) ℝ}

open WardFlux

namespace WardFlux

local notation "axisSlot" => StressTensor.IsingIII.WardCharge.direction

/-- Only the infinitesimal translation is left at one isolating radius. -/
def TranslationForm (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    ∃ j, Apart j y ∧ ∀ (i : Fin n) (b : Fin 3), translation G l i b j y =
      ∑ r, P (l i) r * fderiv ℝ (K n (Function.update l i r)) y (axisSlot i b)

/-- The identity at one radius propagates to every smaller radius. -/
def Translation (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2) : Prop :=
  ∀ n (l : Fin n → Fin 2) (y : Config 2 n) (j : ℕ), Apart j y →
    ∀ (i : Fin n) (b : Fin 3), translation G l i b j y = fderiv ℝ (K n l) y (axisSlot i b)

theorem Translation.affine (hq : Translation G K) (hl : Leading G K Δ)
    (hg : G.IsConformal (fun _ => Δ)) (hc : UnitControl G)
    (ht : HasStressThreePoint G Δ) (hk : UnitTwoPoint K Δ)
    (hs : MagneticSmooth K) : AffineLimit G K Δ where
  shift n l i b := ShellLimit.of_equal (fun j y hy => hq n l y j hy i b)
    fun y hy => ((hs n l y hy).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  first _ := affine_normalized hl hg hc ht hk

theorem dilation_normalized (hl : Leading G K Δ)
    (hg : G.IsConformal (fun _ => Δ)) (hc : UnitControl G)
    (ht : HasStressThreePoint G Δ) (hk : UnitTwoPoint K Δ)
    {n j : ℕ} (l : Fin n → Fin 2) {y : Config 2 n} (hy : Apart j y) (i : Fin n) :
    dilation G l i j y = Δ * K n l y := by
  have h := tendsto_finsetSum Finset.univ fun a _ =>
    (affine_normalized hl hg hc ht hk l i a a).point y hy.injective
  simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, show 3 * (Δ/3 * K n l y) = Δ * K n l y by ring] at h
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [eventually_ge_atTop j] with k hjk
  exact dilation_eq hg hy hjk l i

theorem TranslationForm.normalized (hq : TranslationForm G K P) (hl : Leading G K Δ)
    (hg : G.IsConformal (fun _ => Δ)) (hc : UnitControl G)
    (ht : HasStressThreePoint G Δ) (hk : UnitTwoPoint K Δ)
    (hs : MagneticSmooth K) (hΔ : 0 < Δ) : Translation G K := by
  have ha : ActsOnMultiplet G K P (Δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro n l y hy
    obtain ⟨j, hj, h⟩ := hq n l y hy
    refine ⟨j, hj, fun i => ⟨h i, ?_⟩⟩
    rw [dilation_normalized hl hg hc ht hk l hj i]
    simp [Matrix.one_apply, mul_ite, ite_mul]
  have hP := ha.translation_matrix hg ht hk hs hΔ
  intro n l y k hk' i b
  obtain ⟨j, hj, h⟩ := hq n l y hk'.injective
  have he : translation G l i b k y = translation G l i b j y := by
    rcases le_total k j with h₀ | h₀
    · exact translation_eq hg hk' h₀ l i b
    exact (translation_eq hg hj h₀ l i b).symm
  rw [he, h i b, hP]
  simp [Matrix.one_apply, ite_mul]

end WardFlux

/-- Three-spin fusion supplies the full affine moment. Only the translation
of the lowest magnetic layer is needed, with its coefficient left free. -/
theorem ward_of_fusion (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (ht : HasStressThreePoint G Δ) (he : HasCenterTail G Δ B)
    (hf : Fusion.Magnetic K Δ) (hq : TranslationForm G K P)
    (hw : WardSmallInsertion Δ (magneticInsertion K Δ B)) :
    Ward μ Δ (magneticInsertion K Δ B) := by
  have hk : MagneticSmooth K := fun n l x hx => (h.analytic n l x hx).contDiffAt
  have hl := leading_of_fusion hν hS h hG hg hp ht hf
  have hc := unitControl_of_limit hν hS h hG hg hp
  have hq' := hq.normalized hl hg hc ht h.normalization hk (by linarith [h.lower])
  exact ward_of_model_affine_limit hν hS h hG hg hp (hp.bound hg)
    (he.insertion hν hS h hG hg hp) he.strainTail (hq'.affine hl hg hc ht h.normalization hk) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
