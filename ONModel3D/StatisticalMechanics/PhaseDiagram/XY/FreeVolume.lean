module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Determination
import Mathlib.Probability.ProductMeasure

/-! Realize the free system in a larger volume by setting to zero every
coupling without both endpoints in the original volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {Λ Ω S : Finset Site} {β γ : ℝ}

def freeCoupling (β : ℝ) (Λ Ω : Finset Site) (e : ↥(incidentBonds Ω)) : ℝ :=
  if e.val.1 ∈ Λ ∧ target e.val ∈ Λ then β else 0

def freeLaw (β : ℝ) (Λ : Finset Site) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw β Λ 0 aligned

theorem freeCoupling_nonneg (hβ : 0 ≤ β) (Λ Ω : Finset Site) (e : ↥(incidentBonds Ω)) :
    0 ≤ freeCoupling β Λ Ω e :=
  by
    unfold freeCoupling
    split
    · exact hβ
    · exact le_rfl

theorem freeCoupling_le (hβ : 0 ≤ β) (hle : β ≤ γ) (h : Λ ⊆ Ω) (e : ↥(incidentBonds Ω)) :
    freeCoupling β Λ Ω e ≤ freeCoupling γ Ω Ω e := by
  by_cases he : e.val.1 ∈ Λ ∧ target e.val ∈ Λ
  · rw [freeCoupling,freeCoupling,ite_eq_left he,ite_eq_left ⟨h he.1,h he.2⟩]
    exact hle
  · rw [freeCoupling,ite_eq_right he]
    exact freeCoupling_nonneg (hβ.trans hle) _ _ _

theorem free_bond (β : ℝ) (h : Λ ⊆ Ω) (η : Pattern 2 Ω) (e : ↥(incidentBonds Ω)) :
    let ξ := Finset.restrict₂ (π := fun _ => Spin 2) h η
    β * ⟪field Λ 0 ξ e.val.1,field Λ 0 ξ (target e.val)⟫_ℝ =
      freeCoupling β Λ Ω e * re (bondCharge Ω e (points ↥Ω η) * 1) := by
  intro ξ
  by_cases hx : e.val.1 ∈ Λ
  · by_cases hy : target e.val ∈ Λ
    · simp only [field,dite_eq_left hx,dite_eq_left hy,inner_eq,freeCoupling,
        ite_eq_left (And.intro hx hy),bondCharge,inside,dite_eq_left (h hx),dite_eq_left (h hy),mul_one]
      rfl
    · simp [field,hy,freeCoupling]
  · simp [field,hx,freeCoupling]

theorem free_weight (β : ℝ) (h : Λ ⊆ Ω) (η : Pattern 2 Ω) :
    weight β Λ 0 (Finset.restrict₂ (π := fun _ => Spin 2) h η) =
      angleWeight (bondCharge Ω) (freeCoupling β Λ Ω) 1 (points ↥Ω η) := by
  let ξ := Finset.restrict₂ (π := fun _ => Spin 2) h η
  let C (e : Site × Fin 3) := ⟪field Λ 0 ξ e.1,field Λ 0 ξ (target e)⟫_ℝ
  have he : ∑ e ∈ incidentBonds Λ, C e = ∑ e ∈ incidentBonds Ω, C e := by
    apply Finset.sum_subset (incident_mono h)
    intro e _ hn
    have hx := (not_or.mp (mt mem_incident.mpr hn)).1
    simp [C,field,hx]
  change Real.exp (β * ∑ e ∈ incidentBonds Λ, C e) = _
  rw [he,← Finset.sum_coe_sort,Finset.mul_sum,angleWeight]
  exact congrArg Real.exp (Finset.sum_congr rfl fun e _ => free_bond β h η e)

theorem integral_restrict_reference {N : ℕ+} (h : Λ ⊆ Ω) {F : Pattern N Λ → ℝ}
    (hf : Continuous F) :
    (∫ η, F (Finset.restrict₂ (π := fun _ => Spin N) h η) ∂reference N Ω) =
      ∫ ξ, F ξ ∂reference N Λ := by
  have he : reference N Λ =
      (reference N Ω).map (Finset.restrict₂ (π := fun _ => Spin N) h) :=
    isProjectiveMeasureFamily_pi (fun _ : Site => sphereLaw N) Ω Λ h
  rw [he]
  exact (integral_map (Finset.measurable_restrict₂ (X := fun _ => Spin N) h).aemeasurable
    hf.aestronglyMeasurable).symm

theorem readings_free (β : ℝ) (hs : S ⊆ Λ) (h : Λ ⊆ Ω) (p : Charge ↥S) (z : Circle) :
    readings (freeLaw β Λ) (observe (chargeTest p z)) =
      angleAverage (bondCharge Ω) (freeCoupling β Λ Ω) 1
        (realTest (extendCharge (hs.trans h) p) z) := by
  let W := angleWeight (bondCharge Ω) (freeCoupling β Λ Ω) 1
  let F := observe (chargeTest p z)
  have he (G : (↥Ω → Circle) → ℝ) :=
    (points_preserving ↥Ω).integral_comp (points ↥Ω).measurableEmbedding G
  have hc := continuous_weight (N := 2) β Λ 0
  have hf : Continuous fun η => F (fillRegion Λ aligned η) * weight β Λ 0 η :=
    (F.continuous.comp (continuous_fill Λ aligned)).mul hc
  rw [readings,freeLaw,integral_volumeLaw,finiteExpectation,angleAverage,partition,
    ← he W,← he (fun x => realTest (extendCharge (hs.trans h) p) z x * W x)]
  dsimp only
  rw [← integral_restrict_reference h hf,← integral_restrict_reference h hc]
  simp only [free_weight β h,F,W,observe_charge_fill hs]
  rfl

theorem readings_free_le (hβ : 0 ≤ β) (hle : β ≤ γ) (hs : S ⊆ Λ) (h : Λ ⊆ Ω)
    (p : Charge ↥S) (z : Circle) :
    readings (freeLaw β Λ) (observe (chargeTest p z)) ≤
      readings (freeLaw γ Ω) (observe (chargeTest p 1)) := by
  rw [readings_free β hs h,readings_free γ (hs.trans h) (Finset.Subset.refl Ω)]
  exact comparison _ (freeCoupling_nonneg hβ Λ Ω) (freeCoupling_le hβ hle h) _ _ _

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
