module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Wire
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Monomial
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith

/-! A wired spin paired with an orthogonally covariant vector produces
a scalar matrix. Its scalar is the exact aligned-boundary expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics PhaseDiagram
open FixedCenter.Large.Charge (Pairing)
open scoped InnerProductSpace

variable {G : SpinConfiguration 2 → SpinSpace 2} {i j : Fin 2}

/-- The coefficient with the common angle integrated out. -/
def entry (β : ℝ) (D : Finset Site) (G : SpinConfiguration 2 → SpinSpace 2)
    (i j : Fin 2) : ℝ :=
  2 * ∫ u : Spin 2, u.val i * (∫ σ, (G σ) j ∂(updateLaw β D (fun _ => u)).toMeasure)
    ∂sphereLaw 2

def alignedMean (β : ℝ) (D : Finset Site) (G : SpinConfiguration 2 → SpinSpace 2) : ℝ :=
  ∫ σ, ⟪XY.axis.val, G σ⟫_ℝ ∂(XY.plusLaw β D).toMeasure

def Covariant (G : SpinConfiguration 2 → SpinSpace 2) : Prop :=
  ∀ (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ : SpinConfiguration 2),
    G (rotateConfig U σ) = U (G σ)

private theorem update_rotate (β : ℝ) (D : Finset Site) (u : Spin 2)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(updateLaw β D (fun _ => rotateSpin U u)).toMeasure) =
      ∫ σ, F (rotateConfig U σ) ∂(updateLaw β D (fun _ => u)).toMeasure := by
  change (∫ σ, F σ ∂(updateLaw β D (rotateConfig U (fun _ => u))).toMeasure) = _
  rw [← rotate_updateLaw, rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable hF.aestronglyMeasurable]

private theorem entry_rotate (β : ℝ) (D : Finset Site) (hG : Continuous G) (he : Covariant G)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (i j : Fin 2) :
    entry β D G i j =
      2 * ∫ u : Spin 2, (U u.val) i *
        (∫ σ, (U (G σ)) j ∂(updateLaw β D (fun _ => u)).toMeasure) ∂sphereLaw 2 := by
  rw [entry, ← (rotateSpin_measurePreserving U).integral_comp
    (rotateSpin U).measurableEmbedding]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  have hc : Continuous fun σ => (G σ) j := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hG
  have hz := update_rotate β D u U hc
  simp only [he U] at hz
  exact congrArg ((U u.val) i * ·) hz

theorem entry_off (β : ℝ) (D : Finset Site) (hG : Continuous G) (he : Covariant G)
    (hij : i ≠ j) : entry β D G i j = 0 := by
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := Pairing.flip i
  have hi (x : SpinSpace 2) : U x i = -x i := by
    exact (Pairing.flip_apply (N := 2) i i x).trans (ite_eq_left rfl)
  have hj (x : SpinSpace 2) : U x j = x j := by
    exact (Pairing.flip_apply (N := 2) i j x).trans (ite_eq_right hij.symm)
  have h := entry_rotate β D hG he U i j
  simp only [hi, hj, neg_mul, integral_neg, mul_neg] at h
  change entry β D G i j = -entry β D G i j at h
  linarith

theorem entry_diag (β : ℝ) (D : Finset Site) (hG : Continuous G) (he : Covariant G)
    (i j : Fin 2) : entry β D G i i = entry β D G j j := by
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have h (x : SpinSpace 2) : U x i = x j := by
    change x (Equiv.swap i j i) = x j
    rw [Equiv.swap_apply_left]
  simpa only [h, entry] using entry_rotate β D hG he U i i

/-- Every choice of the common angle gives the same longitudinal mean. -/
theorem common_angle (β : ℝ) (D : Finset Site) (hG : Continuous G) (he : Covariant G)
    (u : Spin 2) :
    (∫ σ, ⟪u.val, G σ⟫_ℝ ∂(updateLaw β D (fun _ => u)).toMeasure) = alignedMean β D G := by
  let U := (ℝ ∙ (XY.axis.val - u.val))ᗮ.reflection
  have hu : U XY.axis.val = u.val :=
    Submodule.reflection_sub ((norm_eq_of_mem_sphere XY.axis).trans
      (norm_eq_of_mem_sphere u).symm)
  have hu' : rotateSpin U XY.axis = u := Subtype.ext hu
  have hc : Continuous fun σ => ⟪u.val, G σ⟫_ℝ := continuous_const.inner hG
  have h := update_rotate β D XY.axis U hc
  rw [hu'] at h
  refine h.trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun σ => ?_
  dsimp only
  rw [he U, ← hu, U.inner_map_map]

private theorem entry_sum (β : ℝ) (D : Finset Site) (hG : Continuous G) (he : Covariant G) :
    ∑ i, entry β D G i i = 2 * alignedMean β D G := by
  let f (i : Fin 2) (u : Spin 2) : ℝ :=
    u.val i * (∫ σ, (G σ) i ∂(updateLaw β D (fun _ => u)).toMeasure)
  have hg (i : Fin 2) : Continuous fun σ => (G σ) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hG
  have hi (i : Fin 2) : Integrable (f i) (sphereLaw 2) := by
    have hu : Continuous fun u : Spin 2 => updateLaw β D (fun _ => u) :=
      (continuous_updateLaw 2 β D).comp (continuous_pi fun _ => continuous_id)
    have hv : Continuous fun u : Spin 2 => u.val i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtypeVal
    have hc : Continuous (f i) := hv.mul
        ((ProbabilityMeasure.continuous_integral_continuousMap
          (⟨_,hg i⟩ : C(SpinConfiguration 2, ℝ))).comp hu)
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h (u : Spin 2) : ∑ i, f i u = alignedMean β D G := by
    let μ := (updateLaw β D (fun _ => u)).toMeasure
    have hi' (i : Fin 2) : Integrable (fun σ => u.val i * (G σ) i) μ :=
      ((hg i).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
    rw [← common_angle β D hG he u]
    simp only [f, ← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ => hi' i)]
    apply integral_congr_ae
    exact ae_of_all _ fun σ => by
      dsimp only
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      rfl
  change (∑ i, 2 * ∫ u, f i u ∂sphereLaw 2) = _
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hi i)]
  simp [h]

/-- In two dimensions the first harmonic is twice the joint moment.
The factor two cancels the dimension in the trace identity. -/
theorem entry_eq (β : ℝ) (D : Finset Site) (hG : Continuous G) (he : Covariant G)
    (i j : Fin 2) :
    entry β D G i j = if i = j then alignedMean β D G else 0 := by
  split
  · rename_i h
    subst j
    have ht := entry_sum β D hG he
    rw [Fin.sum_univ_two, entry_diag β D hG he 0 i, entry_diag β D hG he 1 i] at ht
    linarith
  · exact entry_off β D hG he ‹_›

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
