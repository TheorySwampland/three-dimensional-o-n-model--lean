module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean.Definition
public import ONModel3D.StatisticalMechanics.Translation

/-! Refine a table without changing its value on any field. The
fiber law is the projective identity of the single product measure
conditional on this field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {n N : ℕ}

private theorem weight_real (W : Reader A) (S : Finset Site) (x : ↥S → A) (ω : Field 2) :
    (W.sensor.given ω).real (event S x) = probability W S x ω := by
  rw [measureReal_def,event,Reference.Sensor.given_cylinder,ENNReal.toReal_ofReal]
  · rfl
  exact Finset.prod_nonneg fun i _ => ((W.sensor.read ω i.val).positive (x i)).le

theorem mean_refine (W : Reader A) (h : box n ⊆ box N)
    {f : (↥(box n) → A) → ℝ} {g : (↥(box N) → A) → ℝ}
    (hf : ∀ x, g x = f (project h x)) : mean W n f = mean W N g := by
  funext ω
  unfold mean
  simp_rw [← weight_real]
  have hh : Set.MapsTo (project (A := A) h) (Finset.univ : Finset (↥(box N) → A))
      (Finset.univ : Finset (↥(box n) → A)) := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hh (fun x => g x * (W.sensor.given ω).real (event (box N) x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← fiber _ h x,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hf y,(Finset.mem_filter.mp hy).2]

open StatisticalMechanics

theorem mean_shift (W : Reader A) {n N : ℕ} (u : Site)
    (h : move u (box n) ⊆ box N) {f : (↥(box n) → A) → ℝ}
    {g : (↥(box N) → A) → ℝ} (hg : ∀ y, g y = f (project h y ∘ moveIndex u (box n)))
    (ω : Field 2) : mean W n f (ω.comp (Reference.translate u)) = mean W N g ω := by
  let e := moveIndex u (box n)
  have hp (x : ↥(box n) → A) :
      probability W (box n) x (ω.comp (Reference.translate u)) =
        probability W (move u (box n)) (x ∘ e.symm) ω := by
    refine Fintype.prod_equiv e _ _ fun i => ?_
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    change (W.law (ω.comp ((Reference.translate u).comp (Reference.translate i.val)))).mass (x i) =
      (W.law (ω.comp (Reference.translate (u+i.val)))).mass (x i)
    rw [Reference.translate_add]
  let F := fun y : ↥(move u (box n)) → A => f (y ∘ e) * probability W (move u (box n)) y ω
  refine Eq.trans (b := ∑ y, F y) ?_ ?_
  · refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl A)) _ F fun x => ?_
    change _ = f (x ∘ e.symm ∘ e) * _
    rw [hp,Equiv.symm_comp_self,Function.comp_id]
    rfl
  simp_rw [mean,← weight_real]
  have hh : Set.MapsTo (project (A := A) h) (Finset.univ : Finset (↥(box N) → A))
      (Finset.univ : Finset (↥(move u (box n)) → A)) := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hh (fun x => g x * (W.sensor.given ω).real (event (box N) x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold F
  rw [← weight_real,← fiber _ h x,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hg y,(Finset.mem_filter.mp hy).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
