module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Finite
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Field
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Region
import Mathlib.Tactic

/-! The free law of a finite region in a homogeneous field as a finite graph, and
the predictions from finitely many of its spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Function MeasureTheory LeeYang CenterPlane ExternalField LayerBridge.Capacity
open scoped InnerProductSpace

variable {N : ℕ+} {β h : ℝ} {e : Spin N} {Λ S : Finset Site}

/-- The couplings inside a region. -/
def grid (β : ℝ) (Λ : Finset Site) (x y : ↥Λ) : ℝ := Color.coupling β x.val y.val

theorem grid_symm (β : ℝ) (Λ : Finset Site) (x y : ↥Λ) : grid β Λ x y = grid β Λ y x :=
  Color.coupling_symm β _ _

theorem grid_nonneg (hβ : 0 ≤ β) (Λ : Finset Site) (x y : ↥Λ) : 0 ≤ grid β Λ x y :=
  Color.coupling_nonneg hβ _ _

/-- The spins of a free region in the field. -/
def plain (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) (η : Pattern N Λ) : ℝ :=
  spins (grid β Λ) (fun _ => h • e.val) η

theorem weight_plain (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) (η : Pattern N Λ) :
    Real.exp (h * ∑ i, ⟪e.val,(η i).val⟫_ℝ) * weight β Λ 0 η = Real.exp (plain β e h Λ η) := by
  let u (x : Site) : SpinSpace N := if hx : x ∈ Λ then (η ⟨x,hx⟩).val else 0
  have hu (x : ↥Λ) : u x.val = (η x).val := dite_eq_left x.property
  have h₁ := Color.sum_incident Λ (g := fun x y => ⟪u x,u y⟫_ℝ) fun x y => real_inner_comm _ _
  have h₂ : ∑ x ∈ Λ, ∑ y ∈ Directional.adjacent x \ Λ, ⟪u x,u y⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y hy => by
      simp [u,(Finset.mem_sdiff.mp hy).2]
  have h₃ : ∑ x : ↥Λ, ∑ y : ↥Λ, grid β Λ x y * ⟪(η x).val,(η y).val⟫_ℝ =
      β * ∑ x ∈ Λ, ∑ y ∈ Directional.adjacent x with y ∈ Λ, ⟪u x,u y⟫_ℝ := by
    rw [Finset.mul_sum,← Finset.sum_coe_sort Λ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Color.sum_coupling β Λ x.val fun y => ⟪u x.val,u y⟫_ℝ]
    exact Finset.sum_congr rfl fun y _ => by rw [hu,hu]; rfl
  rw [h₂,add_zero] at h₁
  change _ * Real.exp (β * ∑ b ∈ incidentBonds Λ, ⟪u b.1,u (target b)⟫_ℝ) = _
  rw [h₁,← Real.exp_add]
  refine congrArg Real.exp ?_
  simp only [plain,spins,Predict.action,vectors,h₃,real_inner_smul_left,← Finset.mul_sum]
  ring

/-- A reading of the region with the field direction outside. -/
def inside (e : Spin N) (Λ : Finset Site) (F : C(SpinConfiguration N,ℝ)) (η : Pattern N Λ) : ℝ :=
  F (fillRegion Λ (fun _ => e) η)

theorem continuous_inside (e : Spin N) (Λ : Finset Site) (F : C(SpinConfiguration N,ℝ)) :
    Continuous (inside e Λ F) := F.continuous.comp (continuous_fill Λ fun _ => e)

theorem integral_free (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N,ℝ)) :
    (∫ σ, F σ ∂(freeLaw β e h Λ).toMeasure) = mean (plain β e h Λ) (inside e Λ F) := by
  have hz := (StatisticalMechanics.partition_pos (N := N) β Λ 0).ne'
  rw [integral_freeLaw]
  simp only [fieldExpectation,finiteExpectation,mul_assoc,weight_plain]
  rw [div_div_div_cancel_right₀ hz]
  rfl

/-- The sites of the region which lie in `S`. -/
def part (Λ S : Finset Site) : Finset ↥Λ := Finset.univ.filter fun x => x.val ∈ S

theorem mem_part {x : ↥Λ} : x ∈ part Λ S ↔ x.val ∈ S := by simp [part]

theorem inside_dependsOn (hS : S ⊆ Λ) {H : C(SpinConfiguration N,ℝ)}
    (hH : DependsOn (⇑H) (S : Set Site)) : DependsOn (inside e Λ H) (part Λ S : Set ↥Λ) := by
  intro ξ ζ he
  refine hH fun x hx => ?_
  have hx' : x ∈ Λ := hS hx
  simp only [fillRegion,dite_eq_left hx']
  exact he ⟨x,hx'⟩ (Finset.mem_coe.mpr (mem_part.mpr hx))

/-- The prediction of `F` from the spins of `S` in a free region. -/
def predicted (β : ℝ) (e : Spin N) (h : ℝ) (Λ S : Finset Site) (F : C(SpinConfiguration N,ℝ)) :
    C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => Predict.given (grid β Λ) (fun _ => h • e.val) (part Λ S) (inside e Λ F)
    fun x => σ x.val,(Predict.continuous_given (part Λ S) (continuous_inside e Λ F)).comp
      (continuous_pi fun x => continuous_apply x.val)⟩

private theorem inside_predicted (F : C(SpinConfiguration N,ℝ)) (η : Pattern N Λ) :
    inside e Λ (predicted β e h Λ S F) η =
      Predict.given (grid β Λ) (fun _ => h • e.val) (part Λ S) (inside e Λ F) η := by
  have h₁ : (fun x : ↥Λ => fillRegion Λ (fun _ => e) η x.val) = η := by
    funext x
    simp [fillRegion]
  exact congrArg (Predict.given (grid β Λ) (fun _ => h • e.val) (part Λ S) (inside e Λ F)) h₁

theorem given_free (hS : S ⊆ Λ) (F : C(SpinConfiguration N,ℝ)) :
    given (freeLaw β e h Λ) (S : Set Site) F =ᵐ[(freeLaw β e h Λ).toMeasure]
      predicted β e h Λ S F := by
  have hd : DependsOn (⇑(predicted β e h Λ S F)) (S : Set Site) := fun σ τ he =>
    Predict.given_dependsOn (part Λ S) _ fun x hx =>
      he x.val (Finset.mem_coe.mpr (mem_part.mp hx))
  refine condExp_eq_of_tests (integrable F _) (integrable _ _)
    (measurable_observed (predicted β e h Λ S F).continuous.measurable hd) fun H hH => ?_
  refine (integral_free β e h Λ (F*H)).trans
    (Eq.trans ?_ (integral_free β e h Λ (predicted β e h Λ S F * H)).symm)
  have h₁ : inside e Λ (predicted β e h Λ S F * H) = fun η =>
      Predict.given (grid β Λ) (fun _ => h • e.val) (part Λ S) (inside e Λ F) η *
        inside e Λ H η := funext fun η => congrArg (· * _) (inside_predicted F η)
  rw [h₁]
  exact (Predict.mean_given_mul (continuous_inside e Λ H) (inside_dependsOn hS hH)
    (continuous_inside e Λ F)).symm

/-- The pairing of two predictions in the free law. -/
theorem overlap_free (hS : S ⊆ Λ) (F G : C(SpinConfiguration N,ℝ)) :
    overlap (freeLaw β e h Λ) (S : Set Site) F G =
      Predict.overlap (grid β Λ) (fun _ => h • e.val) (part Λ S) (inside e Λ F) (inside e Λ G) := by
  have h₁ : overlap (freeLaw β e h Λ) (S : Set Site) F G =
      ∫ σ, (predicted β e h Λ S F * predicted β e h Λ S G) σ ∂(freeLaw β e h Λ).toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [given_free hS F,given_free hS G] with σ h₂ h₃
    rw [h₂,h₃]
    rfl
  rw [h₁,integral_free]
  refine congrArg (mean (plain β e h Λ)) (funext fun η => ?_)
  exact congrArg₂ (· * ·) (inside_predicted F η) (inside_predicted G η)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
