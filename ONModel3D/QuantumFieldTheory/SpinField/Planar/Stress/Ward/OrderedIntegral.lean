module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.OrderedPower

/-! Local integrability of the ordered magnetic majorant, with estimates uniform
in the stress center. The bound on a product of windows allows distinct radii and
arbitrary overlaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace Insertion

variable {n : ℕ} {Δ : ℝ}

/-- A different length and a different integration set may be used in every slot. -/
theorem orderedWeight_box (hΔ : 0 < Δ) (hu : Δ < 3/2)
    {L : Fin n → Set (Point 2)} (hL : ∀ i, volume (L i) ≠ ⊤)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (x : Point 2) :
    IntegrableOn (orderedWeight Δ x) (Set.univ.pi L) ∧
      (∫ y in Set.univ.pi L, orderedWeight Δ x y) ≤
        ∏ i, (((n:ℝ)+2) * rowCost Δ (d i) (L i)) := by
  let ρ (i : Fin n) := volume.restrict (L i)
  have : ∀ i, IsFiniteMeasure (ρ i) := fun i => isFiniteMeasure_restrict.mpr (hL i)
  have h := orderedWeight_product x (le_refl n) ρ _
    (fun i => rowControl hΔ hu (hL i) (hd i))
  have he : (volume : Measure (Config 2 n)).restrict (Set.univ.pi L) = Measure.pi ρ :=
    Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure (Point 2))) L
  unfold IntegrableOn
  rw [he]
  exact h

/-- On a fixed compact magnetic set the integral is bounded uniformly in the
center, including centers on the magnetic supports. -/
theorem orderedWeight_magnetic (hΔ : 0 < Δ) (hu : Δ < 3/2)
    {K : Set (Config 2 n)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Point 2, IntegrableOn (orderedWeight Δ x) K ∧
      (∫ y in K, orderedWeight Δ x y) ≤ C := by
  let L (i : Fin n) := (fun y : Config 2 n => y i) '' K
  have hL (i : Fin n) : volume (L i) ≠ ⊤ :=
    (hK.image (continuous_apply i)).measure_lt_top.ne
  have hsub : K ⊆ Set.univ.pi L := fun y hy i _ => ⟨y, hy, rfl⟩
  let C := ∏ i, (((n:ℝ)+2) * rowCost Δ 1 (L i))
  refine ⟨max 1 C, one_pos.trans_le (le_max_left _ _), fun x => ?_⟩
  obtain ⟨hi, hb⟩ := orderedWeight_box hΔ hu hL (d := fun _ => 1) (fun _ => one_pos) x
  exact ⟨hi.mono_set hsub, (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (ae_of_all _ (orderedWeight_nonneg Δ x)) hi).trans (hb.trans (le_max_right _ _))⟩

/-- Joint local integrability of the center and all magnetic variables. -/
theorem orderedWeight_integrableOn (hΔ : 0 < Δ) (hu : Δ < 3/2)
    {K : Set (Point 2 × Config 2 n)} (hK : IsCompact K) :
    IntegrableOn (fun p : Point 2 × Config 2 n => orderedWeight Δ p.1 p.2) K := by
  let X := Prod.fst '' K
  let Y := Prod.snd '' K
  have hx : IsCompact X := hK.image continuous_fst
  have hy : IsCompact Y := hK.image continuous_snd
  have : IsFiniteMeasure ((volume : Measure (Point 2)).restrict X) :=
    isFiniteMeasure_restrict.mpr hx.measure_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure (Config 2 n)).restrict Y) :=
    isFiniteMeasure_restrict.mpr hy.measure_lt_top.ne
  obtain ⟨C, _, hC⟩ := orderedWeight_magnetic hΔ hu hy
  have hsub : K ⊆ X ×ˢ Y :=
    fun p hp => ⟨Set.mem_image_of_mem Prod.fst hp, Set.mem_image_of_mem Prod.snd hp⟩
  refine IntegrableOn.mono_set ?_ hsub
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm := orderedWeight_measurable Δ n
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun x => (hC x).1), ?_⟩
  simp only [Real.norm_of_nonneg (orderedWeight_nonneg _ _ _)]
  refine (integrable_const C).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (integral_nonneg (orderedWeight_nonneg Δ x))]
  exact (hC x).2

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
