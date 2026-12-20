module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Comparison
public import ONModel3D.StatisticalMechanics.Specification

/-! Exact identification of every interior and crossing bond of the
two-component specification with a circle character and an exterior phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {Λ S : Finset Site} {β γ : ℝ}

def axis : Spin 2 := point.symm 1
def aligned : SpinConfiguration 2 := fun _ => axis

@[simp] theorem point_axis : point axis = 1 := point.apply_symm_apply _

def evaluation {I : Type} (i : I) : Charge I where
  toFun z := z i
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply i

def inside (Λ : Finset Site) (x : Site) : Charge ↥Λ :=
  if h : x ∈ Λ then evaluation ⟨x,h⟩ else 1

def outside (Λ : Finset Site) (σ : SpinConfiguration 2) (x : Site) : Circle :=
  if x ∈ Λ then 1 else point (σ x)

def bondCharge (Λ : Finset Site) (e : ↥(incidentBonds Λ)) : Charge ↥Λ :=
  inside Λ e.val.1 / inside Λ (target e.val)

def bondPhase (Λ : Finset Site) (σ : SpinConfiguration 2) (e : ↥(incidentBonds Λ)) : Circle :=
  outside Λ σ e.val.1 / outside Λ σ (target e.val)

@[simp] theorem aligned_bondPhase (Λ : Finset Site) : bondPhase Λ aligned = 1 := by
  funext e
  simp [bondPhase,outside,aligned]

theorem point_fill (Λ : Finset Site) (σ : SpinConfiguration 2) (η : Pattern 2 Λ) (x : Site) :
    point (fillRegion Λ σ η x) = inside Λ x (points ↥Λ η) * outside Λ σ x := by
  by_cases h : x ∈ Λ
  · simp only [fillRegion,dite_eq_left h,inside,outside,ite_eq_left h,mul_one]
    rfl
  · simp only [fillRegion,dite_eq_right h,inside,outside,ite_eq_right h]
    exact (one_mul (point (σ x))).symm

theorem bond_inner (σ : SpinConfiguration 2) (η : Pattern 2 Λ) (e : ↥(incidentBonds Λ)) :
    ⟪(fillRegion Λ σ η e.val.1).val,(fillRegion Λ σ η (target e.val)).val⟫_ℝ =
      re (bondCharge Λ e (points ↥Λ η) * bondPhase Λ σ e) := by
  rw [inner_eq,point_fill,point_fill,mul_div_mul_comm]
  rfl

theorem weight_eq_angle (β : ℝ) (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    weight β Λ (fun x => (σ x).val) η =
      angleWeight (bondCharge Λ) (fun _ => β) (bondPhase Λ σ) (points ↥Λ η) := by
  rw [weight_fill,angleWeight,← Finset.mul_sum]
  apply congrArg (fun v : ℝ => Real.exp (β*v))
  rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun e _ => bond_inner σ η e

def chargeTest (p : Charge ↥S) (z : Circle) : C(Pattern 2 S,ℝ) :=
  (realTest p z).comp ⟨points ↥S,(points ↥S).continuous⟩

def extendCharge (h : S ⊆ Λ) (p : Charge ↥S) : Charge ↥Λ :=
  p.comp
    { toFun := fun y i => y ⟨i.val,h i.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun i => continuous_apply (⟨i.val,h i.property⟩ : ↥Λ) }

theorem observe_charge_fill (h : S ⊆ Λ) (p : Charge ↥S) (z : Circle)
    (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    observe (chargeTest p z) (fillRegion Λ σ η) =
      realTest (extendCharge h p) z (points ↥Λ η) := by
  have he : (fun i : ↥S => fillRegion Λ σ η i.val) =
      fun i => η ⟨i.val,h i.property⟩ := by
    funext i
    rw [fillRegion,dite_eq_left (h i.property)]
  exact congrArg (chargeTest p z) he

theorem resample_charge (β : ℝ) (h : S ⊆ Λ) (p : Charge ↥S) (z : Circle)
    (σ : SpinConfiguration 2) :
    resample β Λ (observe (chargeTest p z)) σ =
      angleAverage (bondCharge Λ) (fun _ => β) (bondPhase Λ σ) (realTest (extendCharge h p) z) := by
  let W := angleWeight (bondCharge Λ) (fun _ => β) (bondPhase Λ σ)
  have he (G : (↥Λ → Circle) → ℝ) :=
    (points_preserving ↥Λ).integral_comp (points ↥Λ).measurableEmbedding G
  rw [angleAverage,partition,← he W,← he (fun y => realTest (extendCharge h p) z y * W y)]
  simp only [resample,finiteExpectation,observe_charge_fill h,weight_eq_angle,W]

theorem resample_charge_le (hβ : 0 ≤ β) (hle : β ≤ γ) (h : S ⊆ Λ)
    (p : Charge ↥S) (z : Circle) (σ : SpinConfiguration 2) :
    resample β Λ (observe (chargeTest p z)) σ ≤
      resample γ Λ (observe (chargeTest p 1)) aligned := by
  rw [resample_charge β h,resample_charge γ h,aligned_bondPhase]
  exact comparison _ (fun _ => hβ) (fun _ => hle) _ _ _

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
