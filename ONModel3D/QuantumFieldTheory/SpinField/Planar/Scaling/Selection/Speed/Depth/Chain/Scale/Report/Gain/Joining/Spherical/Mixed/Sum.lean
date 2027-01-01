module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Select
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a telescoped chain the number of possible summands is one
plus twice the number of marks. The cost below this chain is paid
only once even in the term with no split. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word
variable {J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {x : Space J} {P : Space J → Prop} {c : ℝ}

variable {y : Space J} {n : ℕ} {u v : ℕ → Space J}

set_option maxHeartbeats 500000 in
theorem Selects.paired (h : Selects χ y P c) (hc : 1 ≤ c)
    (he : ∀ O : Space J →ₗ[J] J,
      O x = O y + ∑ i ∈ range n, (O (u i) - O (v i)))
    (hu : ∀ i < n, P (u i)) (hv : ∀ i < n, P (v i)) :
    Selects χ x P ((1+2*n)*c) := by
  intro O
  obtain ⟨a,ha,hl⟩ := h O
  let I := insert a ((range n).image u ∪ (range n).image v)
  let f (x) := ‖χ (O x)‖
  have h₀ : a ∈ I := mem_insert_self _ _
  have h₁ (i : ℕ) (hi : i ∈ range n) : u i ∈ I :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem u hi))
  have h₂ (i : ℕ) (hi : i ∈ range n) : v i ∈ I :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem v hi))
  obtain ⟨b,hb,hm⟩ := I.exists_max_image f ⟨_,h₀⟩
  refine ⟨b,?_,?_⟩
  · rcases mem_insert.mp hb with rfl|hb
    · exact ha
    rcases mem_union.mp hb with hb|hb
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact hu _ (mem_range.mp hi)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact hv _ (mem_range.mp hi)
  have h₃ (x) (hx : x ∈ I) : f x ≤ c * f b :=
    (hm x hx).trans (le_mul_of_one_le_left (norm_nonneg _) hc)
  rw [he O,map_add,map_sum]
  refine (norm_add_le _ _).trans (le_trans (add_le_add
    (hl.trans (mul_le_mul_of_nonneg_left (hm a h₀) (zero_le_one.trans hc)))
    ((norm_sum_le _ _).trans
      (show _ ≤ ∑ _i ∈ range n, (c*f b+c*f b) from ?_))) ?_)
  · refine sum_le_sum fun i hi => ?_
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (h₃ _ (h₁ i hi)) (h₃ _ (h₂ i hi)))
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold f
  exact (by ring : c*‖χ (O b)‖ + n*(c*‖χ (O b)‖+c*‖χ (O b)‖) =
    (1+2*n)*c*‖χ (O b)‖).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
