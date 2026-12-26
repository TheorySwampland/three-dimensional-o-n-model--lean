module

public import ONModel3D.StatisticalMechanics.Susceptibility.Bond.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Volume

/-! Read a zero-one radius profile as the free pair on its induced subgraph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond

open MeasureTheory Finset
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (variance spread)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Graph I E} {f q : I → ℝ}

open QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint (response_restrict)
variable {Λ : Finset Site} {β : ℝ}

def region (D : Finset ↥Λ) : Finset Site := D.image Subtype.val

theorem region_subset (D : Finset ↥Λ) : region D ⊆ Λ := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact i.property

@[simp] theorem mem_region (D : Finset ↥Λ) (x : ↥Λ) : x.val ∈ region D ↔ x ∈ D := by
  simp [region,mem_image]

theorem disjoint_region (D : Finset ↥Λ) : Disjoint (region D) (region Dᶜ) := by
  refine Finset.disjoint_left.mpr fun x hx hd => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_compl.mp ((mem_region _ i).mp hd) hi

theorem response_region (hβ : 0 ≤ β) (D : Finset ↥Λ) (a b : ↥Λ) :
    response (freeGraph hβ Λ) (single D) a b = freeResponse hβ (region D) a.val b.val := by
  rw [freeResponse]
  split_ifs with h
  · let p : Site → ℝ := single (region D)
    have ha : (fun i : ↥Λ => p i.val) = single D := by ext; simp [p,single]
    have hb : (fun i : ↥(region D) => p i.val) = 1 := by
      funext i
      exact ite_eq_left i.property
    have hz (x : Site) (hx : x ∉ region D) : p x = 0 := ite_eq_right hx
    have hr := response_restrict hβ (region_subset D) p hz a b h.1 h.2
    rwa [ha,hb] at hr
  rw [not_and_or] at h
  rcases h with h|h
  · have he : a ∉ D := fun e => h ((mem_region D a).mpr e)
    simp [response,single,he]
  have he : b ∉ D := fun e => h ((mem_region D b).mpr e)
  simp [response,single,he]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond
end
