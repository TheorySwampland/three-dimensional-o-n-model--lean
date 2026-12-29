module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Products over finite families of separate balls, and the value of the
empty table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Finset
open Critical.Interaction (UnitTwoPoint)
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel Measured)
open Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Diagram.Forest (children subtree roots length)

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Branching over a finite set of balls. -/
theorem branch_set (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, Q ∈ clusterLaws ν F p →
      ∀ {ι : Type} (J : Finset ι) (v : ι → Point 2) (ρ M : ι → ℝ) (T : ι → Table)
        {c : Point 2} {r : ℝ}, 0 < r → (∀ i ∈ J, 0 < ρ i) →
        (∀ i ∈ J, T i ∈ Clean (Ball (v i) (ρ i))) →
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → 200*(ρ i + ρ j) < radius (v i - v j)) →
        (∀ i ∈ J, radius (v i - c) ≤ r/4) → (∀ i ∈ J, 64*ρ i ≤ r) →
        (∀ i ∈ J, Moved hν F p Q Δ (T i) (v i) (ρ i) (M i)) →
        Moved hν F p Q Δ (∏ i ∈ J, T i) c r (C^J.card * ∏ i ∈ J, M i) ∧
          ∏ i ∈ J, T i ∈ Clean (Ball c r) := by
  classical
  obtain ⟨C,hC,hc⟩ := branch hν
  refine ⟨C,hC,?_⟩
  intro F p Q Δ hQ ι J v ρ M T c r hr hρ hT hv hvc hρr hM
  let e := J.equivFin.symm
  constructor
  · have h := hc hQ (fun i => v (e i)) (fun i => ρ (e i)) (fun i => M (e i)) (fun i => T (e i)) hr
      (fun i => hρ _ (e i).property) (fun i => hT _ (e i).property)
      (fun i j hij => hv _ (e i).property _ (e j).property fun he =>
        hij (e.injective (Subtype.ext he)))
      (fun i => hvc _ (e i).property) (fun i => hρr _ (e i).property)
      fun i => hM _ (e i).property
    rw [Equiv.prod_comp e (fun i : J => T i),Equiv.prod_comp e (fun i : J => M i),
      Finset.prod_coe_sort,Finset.prod_coe_sort] at h
    exact h
  · have hin (i) (hi : i ∈ J) : Ball (v i) (ρ i) ⊆ Ball c r := fun x hx => by
      have h₁ : radius (x - v i) < ρ i := hx
      have h₂ := radius_sub_le x (v i) c
      have h₃ := hvc i hi
      have h₄ := hρr i hi
      have h₅ := hρ i hi
      change radius (x - c) < r
      linarith only [h₁,h₂,h₃,h₄,h₅,hr]
    have key (J' : Finset ι) (hJ : J' ⊆ J) :
        ∏ i ∈ J', T i ∈ Clean (⋃ i ∈ J', Ball (v i) (ρ i)) := by
      induction J' using Finset.induction_on with
      | empty => rw [Finset.prod_empty]; exact clean_one
      | insert i s hi ih =>
        rw [Finset.prod_insert hi,Finset.set_biUnion_insert]
        refine clean_mul (hT i (hJ (Finset.mem_insert_self _ _)))
          (ih ((Finset.subset_insert _ _).trans hJ)) ?_
        refine Set.disjoint_left.mpr fun x hx hy => ?_
        simp only [Set.mem_iUnion] at hy
        obtain ⟨j,hj,hy⟩ := hy
        have hij : i ≠ j := fun he => hi (he ▸ hj)
        have hi' := hJ (Finset.mem_insert_self i s)
        have hj' := hJ (Finset.mem_insert_of_mem hj)
        have h₁ : radius (x - v i) < ρ i := hx
        have h₂ : radius (x - v j) < ρ j := hy
        have h₃ := radius_sub_le (v i) x (v j)
        have h₄ := hv i hi' j hj' hij
        rw [radius_comm (v i) x] at h₃
        linarith only [h₁,h₂,h₃,h₄,hρ i hi',hρ j hj']
    refine clean_mono ?_ (key J Finset.Subset.rfl)
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i,hi,hx⟩ := hx
    exact hin i hi hx

/-- The empty table reads one. -/
theorem value_one (hν : IsFreeBoundaryState betaChi ν) {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} (hS : IsRawField F) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν F p) :
    value (normalizedKernel Q) 1 = 1 := by
  obtain ⟨a,ha,hl⟩ := hQ
  have h := sample_limit hν hS hp ha hl (clean_one (U := Set.univ)) (tracks_cell ha _)
  refine tendsto_nhds_unique h ?_
  have he (i : ℕ) : ∫ σ, sample (Equator.Rigid.axialUnit hν (a i)).val
      (Collision.cell (a i)) 1 σ ∂ν.toMeasure = 1 := by
    have h₁ (σ) : sample (Equator.Rigid.axialUnit hν (a i)).val (Collision.cell (a i)) 1 σ = 1 :=
      map_one _
    simp only [h₁,integral_const,probReal_univ,smul_eq_mul,mul_one]
  simp only [he]
  exact tendsto_const_nhds

/-- The radius of the ball which contains the table of a branch. -/
def extent {s : Shape} (B : ℝ) (x : Data s) : Branch s → ℝ
  | .inl i => size B x (last (.inl i))
  | .inr i => size B x (last (.inr i)) * unit

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
