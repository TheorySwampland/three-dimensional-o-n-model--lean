module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Result

/-! A single positive majorant on the unit scale controls all
translations, orientations, amplitudes and dilations of a sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open Fixed.Construction
open Critical.Interaction (Scales Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)

variable {μ : FieldLaw 2} {g p q : RealTest}

theorem pair_nonneg (hm : RegularLaw μ) (hp : Window p) (hq : Window q) :
    0 ≤ (moment μ [p] [q]).re :=
  hm.stable.nonneg [⟨p,hp⟩] [⟨q,hq⟩]

theorem variance_mono (hm : RegularLaw μ) (hp : Window p) (hq : Window q)
    (hle : ∀ y, p y ≤ q y) : (moment μ [p] [p]).re ≤ (moment μ [q] [q]).re := by
  have hd : Window (q-p) := ⟨hq.1.sub hp.1, fun y => sub_nonneg.mpr (hle y)⟩
  have hu := pair_nonneg hm hp hd
  have hv := pair_nonneg hm hd hq
  have he := moment_add_right hm.products p (q-p) [p] []
  have hf := moment_add_left hm.products p (q-p) [] [q]
  rw [add_sub_cancel] at he hf
  rw [hf, Complex.add_re, he, Complex.add_re]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hu) hv

def variance (μ : FieldLaw 2) (p : RealTest) : ℝ :=
  4 * (moment μ [p+p] [p+p]).re

theorem controlled_of_envelope (hm : RegularLaw μ) (hg : HasCompactSupport ⇑g)
    (hp : Window p) (hle : ∀ y, |g y| ≤ p y) (i : Fin 2) :
    Posterior.Controlled μ (Signal.rate (variance μ p)) (max 2 (variance μ p))
      (fun ω => ω (componentTest i g)) := by
  have hq : Window (p+p) := ⟨hp.1.add hp.1, fun y => add_nonneg (hp.2 y) (hp.2 y)⟩
  have hk : Window (g+p) := ⟨hg.add hp.1, fun y => by
    change 0 ≤ g y + p y
    linarith only [(neg_le_abs (g y)).trans (hle y)]⟩
  have h₁ := variance_mono hm hk hq (fun y =>
    add_le_add_left ((le_abs_self (g y)).trans (hle y)) (p y))
  have h₂ := variance_mono hm hp hq (fun y => le_add_of_nonneg_right (hp.2 y))
  simpa only [add_sub_cancel_right,variance] using
    controlled_component hm hk hp (pair_nonneg hm hq hq) h₁ h₂ i

theorem controlled_map {T : Field 2 → Field 2} {X : Field 2 → ℝ} {c B : ℝ}
    (ht : MeasurePreserving T μ.toMeasure μ.toMeasure) (h : Posterior.Controlled μ c B X) :
    Posterior.Controlled μ c B (fun ω => X (T ω)) := by
  have he {Y : Field 2 → ℝ} (hy : Integrable Y μ.toMeasure) :
      (∫ ω, Y (T ω) ∂μ.toMeasure) = ∫ ω, Y ω ∂μ.toMeasure := by
    conv_rhs => rw [← ht.map_eq]
    exact (integral_map ht.measurable.aemeasurable
      (by rw [ht.map_eq]; exact hy.aestronglyMeasurable)).symm
  exact ⟨h.measurable.comp ht.measurable,ht.integrable_comp_of_integrable h.integrable_sq,
    (he h.integrable_sq).le.trans h.sq,ht.integrable_comp_of_integrable h.integrable_exp,
    (he h.integrable_exp).le.trans h.exp⟩

theorem controlled_scaled {N : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {Δ : ℝ}
    (hm : RegularLaw μ) (hw : Reconstructs μ N W) (hd : Scales μ Δ)
    (hg : HasCompactSupport ⇑g) (hp : Window p) (hle : ∀ y, |g y| ≤ p y)
    (i : Fin 2) (z : QFTInfra.Foundation.Point 2) (a : Spacing)
    (he : ∀ y, q (a.val • y + z) = a.val ^ (Δ - 3) * g y) :
    Posterior.Controlled μ (Signal.rate (variance μ p)) (max 2 (variance μ p))
      (fun ω => ω (componentTest i q)) := by
  have hI : (1 : Tensor).transpose * 1 = 1 := by simp
  let U := Transformation.Similarity.test 1 hI z a Δ
  have hu : MeasurePreserving (fun ω : Field 2 => ω.comp U) μ.toMeasure μ.toMeasure :=
    ⟨(U.precomp ℝ).continuous.measurable, congrArg ProbabilityMeasure.toMeasure
      (Transformation.Similarity.law_of_scales hm hw hd 1 hI z a)⟩
  have hf : componentTest (N := 2) i q = U (componentTest i g) := by
    refine Transformation.Similarity.eq_test 1 hI z a ?_
    intro y
    rw [Matrix.one_mulVec]
    change q (a.val • y + z) • EuclideanSpace.single i (1:ℝ) =
      a.val ^ (Δ-3) • (g y • EuclideanSpace.single i (1:ℝ))
    rw [he,mul_smul]
  rw [hf]
  exact controlled_map hu (controlled_of_envelope hm hg hp hle i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
