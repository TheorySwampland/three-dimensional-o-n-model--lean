module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Sum

/-! # The avoiding mass between the two panels in large finite volumes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (axial)
open NonGaussian.Bridge.Prediction (eventually_face)
open Window.Bridge (miss)
open Stress.Fixed.Construction.Displacement

variable {J U V : Finset Site} {o x : Site} {r R : ℕ} {δ : ℝ}
    {μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

theorem box_add {p q : ℕ} {y z : Site} (hy : y ∈ box p) (hz : z ∈ box q) :
    y + z ∈ box (p+q) := by
  rw [box_mem_iff] at hy hz ⊢
  intro i
  have h₁ := hy i
  have h₂ := hz i
  rw [Pi.add_apply]
  push_cast
  omega

theorem box_sub {p q : ℕ} {y z : Site} (hy : y ∈ box p) (hz : z ∈ box q) :
    y - z ∈ box (p+q) := by
  rw [box_mem_iff] at hy hz ⊢
  intro i
  have h₁ := hy i
  have h₂ := hz i
  rw [Pi.sub_apply]
  push_cast
  omega

theorem box_grow {p q : ℕ} (h : p ≤ q) : box p ⊆ box q := by
  intro y hy
  rw [box_mem_iff] at hy ⊢
  intro i
  have := hy i
  omega

theorem fits {Λ : Finset Site} (hr : 2*r ≤ R) (hx : x ∈ move o (box r))
    (h : move o (box (r+(r+R))) ⊆ Λ) : Fits Λ o R (r+R) x := by
  have hx' := mem_cube.mp hx
  refine ⟨fun z hz => h (mem_cube.mpr ?_),fun z hz => ?_,box_grow (by omega) hx'⟩
  · rw [add_sub_right_comm]
    exact box_add hx' hz
  rw [← sub_sub_sub_cancel_right z x o,add_comm r R]
  exact box_sub hz hx'

theorem exits (hμ : IsFreeBoundaryState betaChi μ) (hr : 2*r ≤ R)
    (hU : U ⊆ move o (box r)) (hV : V ⊆ move o (box r)) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ x ∈ U, ∀ y ∈ V, Exits μ Λ o R x y :=
  (eventually_all_finset U).mpr fun _ hx => (eventually_all_finset V).mpr fun _ hy =>
    eventually_all.mpr fun e => eventually_face hμ (mem_cube.mp (hU hx)) (mem_cube.mp (hV hy)) hr e

/-- Few missing sites in a large cube leave little mass between the panels. -/
theorem total (hμ : IsFreeBoundaryState betaChi μ) (hr : 2*r ≤ R)
    (hU : U ⊆ move o (box r)) (hV : V ⊆ move o (box r))
    (hu : ∀ x ∈ U, 1 ≤ x 0 ∧ x 0 ≤ r) (hv : ∀ y ∈ V, y 0 ≤ 0)
    (hδ : ∀ d ∈ box (2*r), 12 * axial μ R ≤ δ * twoPoint μ d) :
    ∀ᶠ Λ : Finset Site in atTop, (∑ x ∈ U, ∑ y ∈ V, miss μ J x y Λ) ≤
      (box (2*r)).card * (r * (missing J o R).card : ℕ) + (U.card * V.card : ℝ) * δ := by
  filter_upwards [exits hμ hr hU hV,eventually_ge_atTop (move o (box (r+(r+R))))] with Λ he hΛ
  have hc : (U.card * V.card : ℝ) * δ =
      ∑ d ∈ box (2*r), ((U.filter fun x => x + d ∈ V).card : ℝ) * δ := by
    rw [← sum_mul]
    congr 1
    have h := by_displacement hU hV (fun _ _ => 1)
    simpa only [sum_const,nsmul_eq_mul,mul_one] using h
  rw [by_displacement hU hV,hc,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have h0 : (0:Site) ∈ box (r+R) := by
    rw [box_mem_iff]
    intro i
    rw [Pi.zero_apply]
    omega
  exact row hμ (m := r+R) (fun x hx => fits hr (hU (mem_filter.mp hx).1) hΛ) h0
    ⟨d,box_grow (by omega) hd⟩
    (fun x hx => he x (mem_filter.mp hx).1 _ (mem_filter.mp hx).2)
    (fun x hx => hu x (mem_filter.mp hx).1) (fun x hx => hv _ (mem_filter.mp hx).2) (hδ d hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole
end
