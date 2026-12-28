module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Reduction

/-! # Refreshing a finite set of private heights

The fresh table is used on the selected sites only. Its coordinates
outside the selection can be integrated out before the dose estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory
open scoped ENNReal

open Set

def splice (S : Finset Site) (p : Table × Table) : Table :=
  fun j => if j ∈ S then p.2 j else p.1 j

def refill (S : Finset Site) (b : Table) (v : ↥S → unitInterval) : Table :=
  fun j => if h : j ∈ S then v ⟨j,h⟩ else b j

theorem measurable_splice (S : Finset Site) : Measurable (splice S) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j ∈ S
  · simp only [splice,ite_eq_left hj]
    exact (measurable_pi_apply j).comp measurable_snd
  · simp only [splice,ite_eq_right hj]
    exact (measurable_pi_apply j).comp measurable_fst

theorem measurable_refill (S : Finset Site) (b : Table) : Measurable (refill S b) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j ∈ S
  · simp only [refill,dite_eq_left hj]
    exact measurable_pi_apply _
  · simp only [refill,dite_eq_right hj]
    exact measurable_const

theorem preimage_splice (S T : Finset Site) (U : Site → Set unitInterval) :
    splice S ⁻¹' Set.pi (T : Set Site) U =
      Set.pi (↑(T \ S) : Set Site) U ×ˢ Set.pi (↑(T ∩ S) : Set Site) U := by
  ext p
  rw [mem_preimage,mem_prod,mem_pi,mem_pi,mem_pi]
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨hi',hi''⟩ := Finset.mem_sdiff.mp hi
      simpa only [splice,ite_eq_right hi''] using h i hi'
    · intro i hi
      obtain ⟨hi',hi''⟩ := Finset.mem_inter.mp hi
      simpa only [splice,ite_eq_left hi''] using h i hi'
  · rintro ⟨h₁,h₂⟩ i hi
    by_cases hj : i ∈ S
    · rw [splice,ite_eq_left hj]
      exact h₂ i (Finset.mem_inter.mpr ⟨hi,hj⟩)
    · rw [splice,ite_eq_right hj]
      exact h₁ i (Finset.mem_sdiff.mpr ⟨hi,hj⟩)

theorem preserving_splice (S : Finset Site) :
    MeasurePreserving (splice S) (uniform.prod uniform) uniform := by
  have : SFinite uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  refine ⟨measurable_splice S,?_⟩
  unfold uniform
  apply Measure.eq_infinitePi
  intro T U hU
  rw [Measure.map_apply (measurable_splice S)
    (.pi T.countable_toSet fun i _ => hU i), preimage_splice, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ => hU i), Measure.infinitePi_pi _ (fun i _ => hU i)]
  rw [← Finset.prod_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]

theorem preserving_restrict (S : Finset Site) :
    MeasurePreserving (fun b : Table => fun j : ↥S => b j.val) uniform volume := by
  refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _,?_⟩
  rw [volume_pi]
  exact Measure.infinitePi_map_restrict (fun _ : Site => (volume : Measure unitInterval))

theorem refresh (S : Finset Site) {F : Table → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ b, F b ∂uniform) = ∫⁻ b, ∫⁻ v : ↥S → unitInterval, F (refill S b v) ∂volume ∂uniform := by
  have : SFinite uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  rw [← (preserving_splice S).lintegral_comp hf]
  rw [lintegral_prod (fun p => F (splice S p)) (hf.comp (measurable_splice S)).aemeasurable]
  apply lintegral_congr
  intro b
  refine Eq.trans ?_ ((preserving_restrict S).lintegral_comp (hf.comp (measurable_refill S b)))
  apply lintegral_congr
  intro c
  apply congrArg F
  funext i
  by_cases hi : i ∈ S
  · simp [refill,splice,hi]
  · simp [refill,splice,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
