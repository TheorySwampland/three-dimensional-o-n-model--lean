module

public import ONModel3D.StatisticalMechanics.CenterPlane.Transfer
public import ONModel3D.StatisticalMechanics.Layer

/-! Recover the neighboring sites above an arbitrary known part of the wall,
retaining one extra normal weight if desired (center-plane/diamond.md, (2)). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {k l : Fin 3} {D : Finset Site} {x : Site}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}
variable {I : Set Site} {Z : SpinConfiguration N → ℝ}

def atSiteRatio (β : ℝ) (k : Fin 3) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (x : Site) (u : Rot N) : Ratio N k := Ratio.quotient μ ν k (normalWeight β k x u)

namespace Comparison

variable (c : Comparison β k μ ν)
include c

theorem upper_plain (hβ : 0 < β) (hI : I ⊆ plane k) (hh : ∀ y ∈ I, Known β k μ ν y) :
    AgreesOn μ.toMeasure ν.toMeasure (upper k I ∪ plane k) := by
  let g := fun _ : Site => LinearIsometryEquiv.refl ℝ (SpinSpace N)
  have hu : Matches μ ν k (Ratio.unit N k).val (front β k ∅ g) := by
    simp only [Matches,predict,Ratio.unit,front,Finset.prod_empty]
    change μ.toMeasure[(fun _ => (1:ℝ)) | observed N (plane k)] =ᵐ[μ.toMeasure]
      (fun _ => (1:ℝ)) * ν.toMeasure[(fun _ => (1:ℝ)) | observed N (plane k)]
    rw [condExp_const (observed_le _ _),condExp_const (observed_le _ _)]
    exact Eventually.of_forall fun _ => (one_mul _).symm
  have he := c.upper_matches hβ hI hh (E := ∅) (by simp) (by simp) g (Ratio.unit N k) hu
  rw [Ratio.unit_law] at he
  intro T ht
  have hz (σ : SpinConfiguration N) : 0 ≤ front β k ∅ g σ := (front_pos _ _ _ _ _).le
  have he' := he T ht
  rw [integral_reweight hz,integral_reweight hz] at he'
  simpa only [front,Finset.prod_empty,ContinuousMap.one_apply,mul_one] using he'

theorem upper_normal (hβ : 0 < β) (hI : I ⊆ plane k) (hh : ∀ y ∈ I, Known β k μ ν y)
    (hx : x ∈ plane k) (hn : x ∉ I) (u : Rot N) :
    AgreesOn (reweight μ.toMeasure (normalWeight β k x u))
      (reweight ((atSiteRatio β k μ ν x u).law ν) (normalWeight β k x u))
      (upper k I ∪ plane k) := by
  let g := fun _ : Site => u
  have hp := c.upper_matches hβ hI hh (E := {x}) (by simpa using hx)
    (by simpa using hn) g (atSiteRatio β k μ ν x u)
  simp only [front_singleton,g] at hp
  exact hp (c.ratio_matches hx u)

theorem eq_of_known (hβ : 0 < β) (hh : ∀ y ∈ plane k, Known β k μ ν y) :
    μ = ν := by
  have he := c.upper_plain hβ (Set.Subset.refl _) hh
  apply eq_of_agreesOn_layers hβ c.left c.right (k := k) (show (0:ℤ) < 1 by decide)
  refine he.mono ?_
  rintro y ⟨hy,hy'⟩
  by_cases hy0 : y k = 0
  · exact .inr hy0
  left
  have hy1 : y k = 1 := by omega
  exact ⟨y - Pi.single k 1,by simp [plane,hy1],sub_add_cancel _ _⟩

end Comparison

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
