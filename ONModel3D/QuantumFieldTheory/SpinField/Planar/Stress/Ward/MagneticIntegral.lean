module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MagneticWeight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.OrderedSquare

/-! The magnetic product keeps the same integral estimate in every ordering.
The individual windows have arbitrary independent sizes and may overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace Insertion.Wick

variable {n : ℕ} {Δ : ℝ} {L : Fin n → Set (Point 2)} {d : Fin n → ℝ}

theorem orderedWeight_permuted_box (hΔ : 0 < Δ) (hu : Δ < 3/2)
    (hL : ∀ i, volume (L i) ≠ ⊤) (hd : ∀ i, 0 < d i)
    (e : Equiv.Perm (Fin n)) (x : Point 2) :
    IntegrableOn (fun y : Config 2 n => orderedWeight Δ x (y ∘ e.symm)) (Set.univ.pi L) ∧
      (∫ y : Config 2 n in Set.univ.pi L, orderedWeight Δ x (y ∘ e.symm)) ≤
        ∏ i, (((n:ℝ)+2) * rowCost Δ (d i) (L i)) := by
  let ρ := fun i => (volume : Measure (Point 2)).restrict (L (e.symm i))
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Point 2) e
  have he (y : Config 2 n) : E y = y ∘ e.symm := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin n => Point 2) e y j
  have hm : MeasurePreserving E (volume.restrict (Set.univ.pi L))
      (volume.restrict (Set.univ.pi (L ∘ e.symm))) := by
    have hpi (U : Fin n → Set (Point 2)) :
        (volume : Measure (Config 2 n)).restrict (Set.univ.pi U) =
          Measure.pi (fun i => (volume : Measure (Point 2)).restrict (U i)) :=
      Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure (Point 2))) U
    rw [hpi L, hpi (L ∘ e.symm)]
    have ht := measurePreserving_piCongrLeft (α := fun _ : Fin n => Point 2) ρ e
    simpa only [ρ, Equiv.symm_apply_apply, Function.comp_def] using ht
  obtain ⟨hi, hb⟩ := orderedWeight_box hΔ hu (L := L ∘ e.symm)
    (fun i => hL (e.symm i)) (d := d ∘ e.symm) (fun i => hd _) x
  have he' : (fun y : Config 2 n => orderedWeight Δ x (y ∘ e.symm)) =
      (orderedWeight Δ x) ∘ E := by funext y; rw [Function.comp_apply, he]
  unfold IntegrableOn
  rw [he']
  refine ⟨(hm.integrable_comp_emb E.measurableEmbedding).mpr hi, ?_⟩
  refine (hm.integral_comp' (g := orderedWeight Δ x)).trans_le ?_
  exact hb.trans_eq (Equiv.prod_comp e.symm (fun i => ((n:ℝ)+2) * rowCost Δ (d i) (L i)))

theorem magneticWeight_box (hΔ : 0 < Δ) (hu : Δ < 3/2)
    (hL : ∀ i, volume (L i) ≠ ⊤) (hd : ∀ i, 0 < d i) (e : Equiv.Perm (Fin n)) :
    IntegrableOn (magneticWeight Δ e) (Set.univ.pi L) ∧
      (∫ y in Set.univ.pi L, magneticWeight Δ e y) ≤
        ∏ i, (((n:ℝ)+2) * rowCost Δ (d i) (L i)) := by
  obtain ⟨hi, hb⟩ := orderedWeight_permuted_box hΔ hu hL hd e 0
  have h (y : Config 2 n) := magneticWeight_le_ordered Δ e y 0
  have hm : IntegrableOn (magneticWeight Δ e) (Set.univ.pi L) := by
    refine hi.mono' (magneticWeight_measurable _ _).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (magneticWeight_nonneg _ _ _)]
    exact h y
  exact ⟨hm, (integral_mono hm hi h).trans hb⟩

theorem magneticWeight_sq_box (hΔ : 0 < Δ) (hu : Δ < 3/4)
    (hL : ∀ i, volume (L i) ≠ ⊤) (hd : ∀ i, 0 < d i) (e : Equiv.Perm (Fin n)) :
    IntegrableOn (fun y => magneticWeight Δ e y ^ 2) (Set.univ.pi L) ∧
      (∫ y in Set.univ.pi L, magneticWeight Δ e y ^ 2) ≤
        (2*(n:ℝ)+4)^n * ∏ i, (((n:ℝ)+2) * rowCost (2*Δ) (d i) (L i)) := by
  obtain ⟨hi, hb⟩ := orderedWeight_permuted_box (Δ := 2*Δ)
    (by linarith) (by linarith) hL hd e 0
  let D := (2*(n:ℝ)+4)^n
  have hD : 0 ≤ D := by unfold D; positivity
  have h (y : Config 2 n) : magneticWeight Δ e y ^ 2 ≤ D * orderedWeight (2*Δ) 0 (y ∘ e.symm) :=
    (pow_le_pow_left₀ (magneticWeight_nonneg _ _ _) (magneticWeight_le_ordered Δ e y 0) _).trans
      (orderedWeight_sq_le Δ 0 _)
  have hm : IntegrableOn (fun y => magneticWeight Δ e y ^ 2) (Set.univ.pi L) := by
    refine (hi.const_mul D).mono'
      ((magneticWeight_measurable _ _).pow_const (2:ℕ)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h y
  refine ⟨hm, (integral_mono hm (hi.const_mul D) h).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb hD

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
