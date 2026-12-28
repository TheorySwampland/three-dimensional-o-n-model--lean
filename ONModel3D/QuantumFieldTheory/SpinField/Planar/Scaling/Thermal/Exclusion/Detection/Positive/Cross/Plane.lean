module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Rank

/-! The Hilbert space of the observed zero plane and its genuine
one-step transition under the critical free Gibbs measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace
open CenterPlane (observed observed_le)
open Stiffness.Markov (reindex reindex_symm given condExp_reindex)
open Transfer (plane atPlane preserving)
open Wall (Observable vacuum)

abbrev State := ↥(lpMeas ℝ ℝ (observed 2 (plane 0)) 2 vacuum)

instance complete : CompleteSpace State := by
  let : Fact (observed 2 (plane 0) ≤ (inferInstance : MeasurableSpace (SpinConfiguration 2))) :=
    ⟨observed_le 2 _⟩
  unfold State
  infer_instance

def embed : State →ₗᵢ[ℝ] Space := (lpMeas ℝ ℝ (observed 2 (plane 0)) 2 vacuum).subtypeₗᵢ

def value (x : State) : SpinConfiguration 2 → ℝ :=
  (lpMeas.aestronglyMeasurable x).mk _

theorem measured (x : State) : Measurable[observed 2 (plane 0)] (value x) :=
  (lpMeas.aestronglyMeasurable x).stronglyMeasurable_mk.measurable

theorem agrees (x : State) : ⇑(embed x) =ᵐ[vacuum] value x :=
  (lpMeas.aestronglyMeasurable x).ae_eq_mk

theorem square (x : State) : MemLp (value x) 2 vacuum :=
  (Lp.memLp (embed x)).ae_eq (agrees x)

theorem norm (x : State) : (∫ σ, value x σ ^ 2 ∂vacuum) = ‖x‖ ^ 2 := by
  rw [← embed.norm_map x,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [agrees x] with σ hx
  simp only [Real.inner_apply,hx,sq]

def shift : Space →ₗᵢ[ℝ] Space := Lp.compMeasurePreservingₗᵢ ℝ _ (backward 1)

def heat : State →L[ℝ] State :=
  (condExpL2 ℝ ℝ (observed_le 2 (plane 0))).comp
    (shift.toContinuousLinearMap.comp embed.toContinuousLinearMap)

theorem shift_ae (x : State) :
    ⇑(shift (embed x)) =ᵐ[vacuum] value x ∘ reindex (Transfer.move 1).symm :=
  (Lp.coeFn_compMeasurePreserving _ (backward 1)).trans
    ((backward 1).quasiMeasurePreserving.ae (agrees x))

theorem projected (x : State) :
    value (heat x) =ᵐ[vacuum] given Transfer.law (plane 0) (value x ∘ reindex (Transfer.move 1).symm) := by
  have h := MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (observed_le 2 (plane 0))
    (Lp.memLp (shift (embed x)))
  rw [Lp.toLp_coeFn] at h
  exact (agrees (heat x)).symm.trans (h.trans (condExp_congr_ae (shift_ae x)))

theorem step (x : State) :
    given Transfer.law (plane 1) (value x) =ᵐ[vacuum] atPlane 1 (value (heat x)) := by
  have ht (y : Site) : Transfer.move 1 y ∈ plane 1 ↔ y ∈ plane 0 := by
    change Transfer.move 1 y 2 = (↑(1:ℕ) : ℤ) ↔ y 2 = (↑(0:ℕ) : ℤ)
    simp [Transfer.move]
  let G := value x ∘ reindex (Transfer.move 1).symm
  have hi : Integrable G vacuum :=
    (backward 1).integrable_comp_of_integrable ((square x).integrable one_le_two)
  have he : (fun σ => G (reindex (Transfer.move 1) σ)) = value x :=
    funext fun σ => congrArg (value x) (reindex_symm _ σ)
  have h := condExp_reindex (Transfer.move 1) (preserving 1) ht hi
  rw [he] at h
  exact h.trans ((preserving 1).quasiMeasurePreserving.ae (projected x).symm)

def rep : Transfer.Plane heat := ⟨value,square,norm,step⟩

theorem contraction : ‖heat‖ ≤ 1 := rep.contraction

theorem tests (F : Observable) :
    ∃ R : State →ₗ[ℝ] ℝ, ∀ x, (∫ σ, value x σ * F σ ∂vacuum) = R x := by
  let f := (square_integrable F).toLp _
  refine ⟨(innerSL ℝ f).toLinearMap.comp embed.toLinearMap,fun x => ?_⟩
  change _ = ⟪f,embed x⟫_ℝ
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [agrees x,show ⇑f =ᵐ[vacuum] F from MemLp.coeFn_toLp _] with σ hx hf
  simp only [Real.inner_apply,hx,hf,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane
end
