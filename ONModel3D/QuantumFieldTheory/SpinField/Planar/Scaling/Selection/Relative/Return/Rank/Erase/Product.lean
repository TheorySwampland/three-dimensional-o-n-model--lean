module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Erase.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-! Erasing a disjoint union is iterated integration against
the independent reference spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Finset MeasureTheory StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

local notation "Ω" => SpinConfiguration 2

variable {A B U V : Finset Site} {f g : Ω → ℝ}

private theorem fill_union (h : Disjoint A B) (σ : Ω) (a : Pattern 2 A) (b : Pattern 2 B) :
    fillRegion (A ∪ B) σ (MeasurableEquiv.piFinsetUnion (fun _ => Spin 2) h (a,b)) =
      fillRegion B (fillRegion A σ a) b := by
  funext x
  by_cases hxB : x ∈ B
  · simp only [fillRegion,dite_eq_left hxB,dite_eq_left (mem_union_right A hxB)]
    exact Equiv.piFinsetUnion_right (fun _ => Spin 2) h (f := a) (g := b) hxB _
  · by_cases hxA : x ∈ A
    · simp only [fillRegion,dite_eq_right hxB,dite_eq_left hxA,dite_eq_left (mem_union_left B hxA)]
      exact Equiv.piFinsetUnion_left (fun _ => Spin 2) h (f := a) (g := b) hxA _
    · have hxab : x ∉ A ∪ B := fun hx => (mem_union.mp hx).elim hxA hxB
      simp only [fillRegion,dite_eq_right hxab,dite_eq_right hxA,dite_eq_right hxB]

theorem erase_union (h : Disjoint A B) (hf : Bounded f) (σ : Ω) :
    erase (A ∪ B) f σ = erase A (erase B f) σ := by
  let e := MeasurableEquiv.piFinsetUnion (fun _ => Spin 2) h
  have he : MeasurePreserving e ((reference 2 A).prod (reference 2 B)) (reference 2 (A ∪ B)) :=
    measurePreserving_piFinsetUnion h (fun _ => sphereLaw 2)
  let F (z : Pattern 2 (A ∪ B)) := f (fillRegion (A ∪ B) σ z)
  have hi := (hf.comp (continuous_fill (A ∪ B) σ).measurable).integrable (reference 2 (A ∪ B))
  calc
    _ = ∫ z, F (e z) ∂(reference 2 A).prod (reference 2 B) := (he.integral_comp' F).symm
    _ = ∫ a, ∫ b, F (e (a,b)) ∂reference 2 B ∂reference 2 A :=
      integral_prod _ (he.integrable_comp_of_integrable hi)
    _ = _ := by simp only [F,e,fill_union,erase]

private theorem fill_irrelevant (h : DependsOn f (U : Set Site)) (hd : Disjoint A U)
    (σ : Ω) (a : Pattern 2 A) : f (fillRegion A σ a) = f σ := by
  apply h
  intro i hi
  have hia : i ∉ A := fun hh => disjoint_left.mp hd hh hi
  simp only [fillRegion,dite_eq_right hia]

private theorem erase_irrelevant (h : DependsOn f (U : Set Site)) (hd : Disjoint A U) (σ : Ω) :
    erase A f σ = f σ := by
  simp only [erase,fill_irrelevant h hd,integral_const,probReal_univ,one_smul]

theorem erase_mul (A : Finset Site) (hf : Bounded f) (hg : Bounded g)
    (hu : DependsOn f (U : Set Site)) (hv : DependsOn g (V : Set Site))
    (hd : Disjoint (U ∩ A) (V ∩ A)) :
    erase A (fun σ => f σ * g σ) = fun σ => erase A f σ * erase A g σ := by
  let P := A ∩ U
  let R := A \ P
  have hp : P ⊆ A := inter_subset_left
  have he : R ∪ P = A := (union_comm R P).trans (union_sdiff_of_subset hp)
  have hdis : Disjoint R P := sdiff_disjoint
  have hPV : Disjoint P V := by
    refine disjoint_left.mpr fun x hx hV => ?_
    obtain ⟨hxA,hxU⟩ := mem_inter.mp hx
    exact disjoint_left.mp hd (mem_inter.mpr ⟨hxU,hxA⟩) (mem_inter.mpr ⟨hV,hxA⟩)
  have hRU : Disjoint R U := by
    refine disjoint_left.mpr fun x hx hU => ?_
    exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hU⟩)
  have hRUF : Disjoint R (U \ P) := hRU.mono_right sdiff_subset
  have hProd (σ : Ω) :
      erase P (fun τ => f τ*g τ) σ = erase P f σ*g σ := by
    simp only [erase,fill_irrelevant hv hPV,integral_mul_const]
  funext σ
  rw [← he,erase_union hdis (hf.mul hg),erase_union hdis hf,erase_union hdis hg]
  rw [show erase P (fun τ => f τ*g τ) = fun τ => erase P f τ*g τ from funext hProd,
    show erase P g = g from funext (erase_irrelevant hv hPV),
    erase_irrelevant (erase_depends P hu) hRUF]
  change (∫ η, erase P f (fillRegion R σ η)*g (fillRegion R σ η) ∂reference 2 R) =
    erase P f σ * ∫ η, g (fillRegion R σ η) ∂reference 2 R
  simp only [fill_irrelevant (erase_depends P hu) hRUF,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
