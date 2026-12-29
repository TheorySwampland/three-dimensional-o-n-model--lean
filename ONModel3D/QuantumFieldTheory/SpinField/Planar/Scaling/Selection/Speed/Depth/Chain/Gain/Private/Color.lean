module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Wall
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! Signed color covariance is imposed on the two-bit marginal.
It gives the vector symmetry of the marked means and is preserved
by updating the strict interior at the Gibbs wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Recovery.Layer.Match Recovery.Letter
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {V : Ω → A × Tag.Bits → ℝ}

def Colored (V : Ω → A × Tag.Bits → ℝ) : Prop :=
  ∀ g : Tag.Color, ∀ U, g.Acts U → ∀ σ b,
    ∑ a, V (rotateConfig U σ) (a,g.bits b) = ∑ a, V σ (a,b)

private theorem marker_bits (V : Ω → A × Tag.Bits → ℝ) (j : Fin 2) (σ : Ω) :
    marker V j σ = ∑ b, (∑ a, V σ (a,b)) * Tag.sign (b j) := by
  simp only [marker,Tag.mark,Fintype.sum_prod_type,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem Colored.mark (h : Colored V) (g : Tag.Color) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    (hU : g.Acts U) (σ : Ω) (j : Fin 2) :
    marker V j (rotateConfig U σ) = g.value j (marker V (g.perm j) σ) := by
  rw [marker_bits V j,← Equiv.sum_comp g.bits,marker_bits V (g.perm j)]
  simp only [h g U hU σ _,Tag.Color.sign_bits,Tag.Color.value]
  cases g.negative j <;> simp [Finset.sum_neg_distrib]

theorem Colored.vector {l : ℕ} (h : Colored V) (hv : ∀ a, Continuous (fun σ => V σ a))
    (hs : ∀ a, DependsOn (fun σ => V σ a) (box l : Set Site)) :
    VectorTest (box l) (marker V) where
  flip i j σ := by
    rw [h.mark _ _ (Tag.Color.flip_acts i) σ j]
    simp only [Tag.Color.value,Tag.Color.flip,decide_eq_true_eq,Equiv.refl_apply]
  swap i j σ := by
    rw [h.mark _ _ (Tag.Color.swap_acts i j) σ i]
    simp only [Tag.Color.value,Tag.Color.swap,Bool.false_eq_true,ite_false,Equiv.swap_apply_left]
  continuous j := continuous_finsetSum _ fun a _ => (hv a).mul continuous_const
  support j := by
    intro σ τ hστ
    exact Finset.sum_congr rfl fun a _ => congrArg (· * Tag.mark j a) (hs a hστ)

theorem Colored.wall (h : Colored V) (hv : ∀ a, Continuous (fun σ => V σ a)) (l : ℕ) :
    Colored (Private.wall l V) := by
  intro g U hU σ b
  let μ := (updateLaw betaChi (box (l-1)) σ).toMeasure
  have he (a : A) : Private.wall l V (rotateConfig U σ) (a,g.bits b) =
      ∫ τ, V (rotateConfig U τ) (a,g.bits b) ∂μ := by
    let F : C(Ω,ℝ) := ⟨fun τ => V τ (a,g.bits b),hv _⟩
    change (∫ τ, F τ ∂(updateLaw betaChi (box (l-1)) (rotateConfig U σ)).toMeasure) =
      ∫ τ, (F.comp ⟨rotateConfig U,(rotateConfig U).continuous⟩) τ ∂μ
    rw [integral_updateLaw,integral_updateLaw]
    exact rotate_resample U betaChi (box (l-1)) F σ
  simp_rw [he]
  change (∑ a, ∫ τ, V (rotateConfig U τ) (a,g.bits b) ∂μ) =
    ∑ a, ∫ τ, V τ (a,b) ∂μ
  have hrot (a : A) : Integrable (fun τ => V (rotateConfig U τ) (a,g.bits b)) μ :=
    ((hv (a,g.bits b)).comp (rotateConfig U).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← integral_finsetSum _ (fun a _ => hrot a),
    ← integral_finsetSum _ (fun a _ =>
      (hv (a,b)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_congr_ae (.of_forall fun τ => h g U hU τ b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
