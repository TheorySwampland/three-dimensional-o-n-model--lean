module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Split
public import ONModel3D.StatisticalMechanics.FiniteDLR
public import Mathlib.MeasureTheory.Integral.Prod

/-! Split the product of uniform phases into inner and outer variables.
At fixed projection the inner update has exactly the usual local
weight, up to a positive factor independent of the inner phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (Record)

variable {N : ℕ+} {i j : Fin N} {D Λ J : Finset Site} {F : SpinConfiguration N → ℝ}
open scoped InnerProductSpace

theorem circle_integral_congr (hs : D ⊆ Λ) {f g : (↥Λ → Circle) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ u, (∫ v, f (put hs u v) ∂XY.product (↥D)) =
      ∫ v, g (put hs u v) ∂XY.product (↥D)) :
    (∫ z, f z ∂XY.product (↥Λ)) = ∫ z, g z ∂XY.product (↥Λ) := by
  obtain ⟨J,hd,hu⟩ : ∃ J, Disjoint J D ∧ J ∪ D = Λ :=
    ⟨Λ \ D,Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy,
      Finset.sdiff_union_of_subset hs⟩
  subst Λ
  let e := MeasurableEquiv.piFinsetUnion (fun _ => Circle) hd
  have hp : MeasurePreserving e ((XY.product (↥J)).prod (XY.product (↥D)))
      (XY.product (↥(J ∪ D))) :=
    measurePreserving_piFinsetUnion hd (fun _ => XY.uniform)
  have hi := hp.integrable_comp_of_integrable
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hj := hp.integrable_comp_of_integrable
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [Function.comp_def] at hi hj
  rw [← hp.integral_comp' f,← hp.integral_comp' g,integral_prod _ hi,integral_prod _ hj]
  apply integral_congr_ae
  filter_upwards with ξ
  have hm (v : ↥D → Circle) : put hs (e (ξ,1)) v = e (ξ,v) := by
    funext x
    by_cases hx : x.val ∈ D
    · rw [put,dite_eq_left hx]
      exact (Equiv.piFinsetUnion_right (fun _ => Circle) hd (f := ξ) (g := v) hx x.property).symm
    · have ht := (Finset.mem_union.mp x.property).resolve_right hx
      rw [put,dite_eq_right hx]
      exact (Equiv.piFinsetUnion_left (fun _ => Circle) hd (f := ξ) (g := 1) ht x.property).trans
        (Equiv.piFinsetUnion_left (fun _ => Circle) hd (f := ξ) (g := v) ht x.property).symm
  simpa only [hm] using he (e (ξ,1))

theorem updateSample_put (h : i ≠ j) (hs : D ⊆ Λ) (U : Record i j)
    (τ : SpinConfiguration N) (u : ↥Λ → Circle) (v : ↥D → Circle) :
    updateSample h τ (inside Λ U) (put hs u v) =
      updateSample h (updateSample h τ (inside Λ U) u) (inside D U) v := by
  funext x
  by_cases hx : x ∈ D
  · simp [updateSample,fillRegion,hs hx,hx,Charge.joined,inside,put]
  · by_cases hy : x ∈ Λ <;> simp [updateSample,fillRegion,hx,hy,Charge.joined,inside,put]

def circleExterior (β : ℝ) (D Λ : Finset Site) (ξ : SpinConfiguration N) :=
  Real.exp (β * ∑ e ∈ incidentBonds Λ \ incidentBonds D, ⟪(ξ e.1).val,(ξ (target e)).val⟫_ℝ)

theorem circleWeight_put (h : i ≠ j) (β : ℝ) (hs : D ⊆ Λ) (U : Record i j)
    (τ : SpinConfiguration N) (u : ↥Λ → Circle) (v : ↥D → Circle) :
    weight β Λ (fun x => (τ x).val) (Charge.joined (↥Λ) h (inside Λ U,put hs u v)) =
      circleExterior β D Λ (updateSample h τ (inside Λ U) u) *
        weight β D (fun x => (updateSample h τ (inside Λ U) u x).val)
          (Charge.joined (↥D) h (inside D U,v)) := by
  let ξ := updateSample h τ (inside Λ U) u
  let η := updateSample h ξ (inside D U) v
  have hf (x) (hx : x ∉ D) : η x = ξ x := by simp [η,updateSample,fillRegion,hx]
  rw [weight_fill,weight_fill,circleExterior,← Real.exp_add,← mul_add]
  apply congrArg (fun s : ℝ => Real.exp (β * s))
  change (∑ e ∈ incidentBonds Λ,
    ⟪(updateSample h τ (inside Λ U) (put hs u v) e.1).val,
      (updateSample h τ (inside Λ U) (put hs u v) (target e)).val⟫_ℝ) = _
  rw [updateSample_put,← Finset.sum_sdiff (incident_mono hs)]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have hx := not_or.mp (mt mem_incident.mpr (Finset.mem_sdiff.mp he).2)
  exact congrArg₂ (fun x y : Spin N => ⟪x.val,y.val⟫_ℝ) (hf _ hx.1) (hf _ hx.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
