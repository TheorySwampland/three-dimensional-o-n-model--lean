module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Definition
public import ONModel3D.StatisticalMechanics.Directional.Neighbor
import ONModel3D.StatisticalMechanics.Stiffness.Color.Region
import Mathlib.Tactic.Ring

/-! Split a symmetric bond sum into the two induced subgraphs and a
single sum with the first endpoint inside and the other outside. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample

open Directional (adjacent adjacent_symm)
open ShortArm.Flag (bonds)

theorem sum_bonds (Λ : Finset Site) {g : Site → Site → ℝ} (hg : ∀ x y, g x y = g y x) :
    ∑ e ∈ bonds Λ, g e.1 (target e) =
      (∑ x ∈ Λ, ∑ y ∈ adjacent x with y ∈ Λ, g x y) / 2 := by
  let f (x y : Site) := if x ∈ Λ ∧ y ∈ Λ then g x y else 0
  have hf (x y : Site) : f x y = f y x :=
    if_congr and_comm (hg x y) rfl
  have h0 : (∑ x ∈ Λ, ∑ y ∈ adjacent x \ Λ, f x y) = 0 := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y hy => ?_
    simp [f,(Finset.mem_sdiff.mp hy).2]
  have he : (∑ e ∈ bonds Λ, g e.1 (target e)) =
      ∑ e ∈ incidentBonds Λ, f e.1 (target e) := by
    rw [bonds, Finset.sum_filter]
  rw [he, Stiffness.Color.sum_incident Λ hf, h0, add_zero]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun x hx =>
    Finset.sum_congr rfl fun y hy => ?_)
  exact ite_eq_left ⟨hx,(Finset.mem_filter.mp hy).2⟩

theorem split_bonds {Λ U : Finset Site} (hi : U ⊆ Λ)
    {g : Site → Site → ℝ} (hg : ∀ x y, g x y = g y x) :
    ∑ e ∈ bonds Λ, g e.1 (target e) =
      (∑ e ∈ bonds U, g e.1 (target e)) + (∑ e ∈ bonds (Λ \ U), g e.1 (target e)) +
        ∑ x ∈ U, ∑ y ∈ adjacent x ∩ (Λ \ U), g x y := by
  let f (x y : Site) := if y ∈ adjacent x then g x y else 0
  let d (A B : Finset Site) := ∑ x ∈ A, ∑ y ∈ B, f x y
  have hs (A B : Finset Site) : d A B = d B A := by
    unfold d
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
      if_congr ⟨adjacent_symm,adjacent_symm⟩ (hg x y) rfl
  have hd (B : Finset Site) : d Λ B = d (Λ \ U) B + d U B :=
    (Finset.sum_sdiff hi).symm
  have he (A : Finset Site) : (∑ e ∈ bonds A, g e.1 (target e)) = d A A / 2 := by
    rw [sum_bonds A hg]
    refine congrArg (· / 2) (Finset.sum_congr rfl fun x _ => ?_)
    simp only [f, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp [and_comm]
  have hc : (∑ x ∈ U, ∑ y ∈ adjacent x ∩ (Λ \ U), g x y) = d U (Λ \ U) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [f, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp [and_comm]
  rw [he, he, he, hc, hd, hs (Λ \ U) Λ, hs U Λ, hd, hd, hs (Λ \ U) U]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample
