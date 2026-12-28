module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Test
import all ONModel3D.StatisticalMechanics.FiniteDLR
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Specification

/-! A subcube with arbitrary pins in its exterior has the original Gibbs conditional mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Filter

variable {T U Λ : Finset Site}

/-- A transformation of exterior coordinates leaving the whole interior intact. -/
structure Pins (U : Finset Site) (P : Pattern 2 Λ → Pattern 2 Λ) : Prop where
  cont : Continuous P
  inside : ∀ σ (x : ↥Λ), x.val ∈ U → P σ x = σ x
  outside : ∀ σ τ : Pattern 2 Λ, (∀ x : ↥Λ, x.val ∉ U → σ x = τ x) →
    ∀ x : ↥Λ, x.val ∉ U → P σ x = P τ x

private theorem pinned_union (β : ℝ) (h : Disjoint T U) (hn : neighborhood U ⊆ T ∪ U)
    (F : C(SpinConfiguration 2, ℝ)) (P : Pattern 2 (T ∪ U) → Pattern 2 (T ∪ U))
    (hp : Pins U P) (Y : Pattern 2 (T ∪ U) → ℝ) (A : ℝ) (hy : Test Y A)
    (he : ∀ σ τ : Pattern 2 (T ∪ U),
      (∀ x : ↥(T ∪ U), x.val ∉ U → σ x = τ x) → Y σ = Y τ) :
    (∫ σ, ((F (fillRegion (T ∪ U) XY.aligned (P σ)) -
        resample β U F (fillRegion (T ∪ U) XY.aligned (P σ))) *
      weight β (T ∪ U) 0 (P σ)) * Y σ ∂reference 2 (T ∪ U)) = 0 := by
  have hc := (continuous_fill (T ∪ U) XY.aligned).comp hp.cont
  have hi := (((F.continuous.comp hc).sub ((continuous_resample β U F).comp hc)).mul
    ((continuous_weight β (T ∪ U) 0).comp hp.cont)).integrable_of_hasCompactSupport
      (μ := reference 2 (T ∪ U)) (.of_compactSpace _)
  have hv := hi.mul_bdd (c := A) hy.meas.aestronglyMeasurable
    (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hy.bound σ)
  refine (split_integral h hv).trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards with ξ
  let p : Pattern 2 (T ∪ U) := joinPattern h ξ (fun _ => XY.axis)
  let q : Pattern 2 T := fun x => P p ⟨x.val,Finset.mem_union_left _ x.property⟩
  have ho (η : Pattern 2 U) (x : ↥(T ∪ U)) (hx : x.val ∉ U) :
      joinPattern h ξ η x = p x := by
    have ht := (Finset.mem_union.mp x.property).resolve_right hx
    exact (join_left h ξ η ht x.property).trans (join_left h ξ (fun _ => XY.axis) ht x.property).symm
  have hop (η : Pattern 2 U) : P (joinPattern h ξ η) = joinPattern h q η := by
    funext x
    by_cases hx : x.val ∈ U
    · rw [hp.inside _ x hx,join_right h ξ η hx x.property,join_right h q η hx x.property]
    have ht := (Finset.mem_union.mp x.property).resolve_right hx
    rw [hp.outside _ _ (ho η) x hx,join_left h q η ht x.property]
  obtain ⟨c,hc'⟩ := factor_weight β h (0 : Site → SpinSpace 2) XY.aligned
    (fun x hx he => False.elim (he (hn hx))) q
  have hy' (η : Pattern 2 U) : Y (joinPattern h ξ η) = Y p := he _ _ (ho η)
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, Pi.zero_apply, hop,hy',
    fill_join, hc', ← mul_assoc, integral_mul_const, integral_centered, zero_mul]

theorem Pins.centered (β : ℝ) (hn : neighborhood U ⊆ Λ)
    (F : C(SpinConfiguration 2, ℝ)) {P : Pattern 2 Λ → Pattern 2 Λ} (hp : Pins U P)
    {Y : Pattern 2 Λ → ℝ} {A : ℝ} (hy : Test Y A)
    (he : ∀ σ τ : Pattern 2 Λ, (∀ x : ↥Λ, x.val ∉ U → σ x = τ x) → Y σ = Y τ) :
    (∫ σ, ((F (fillRegion Λ XY.aligned (P σ)) - resample β U F (fillRegion Λ XY.aligned (P σ))) *
      weight β Λ 0 (P σ)) * Y σ ∂reference 2 Λ) = 0 := by
  have hu := (subset_neighborhood U).trans hn
  have hh := pinned_union β (T := Λ \ U) (U := U)
    (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy)
    (by rw [Finset.sdiff_union_of_subset hu]; exact hn) F
  rw [Finset.sdiff_union_of_subset hu] at hh
  exact hh P hp Y A hy he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
