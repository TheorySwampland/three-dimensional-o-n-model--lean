module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Law
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Charges of one, two and three disjoint local readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open MeasureTheory StatisticalMechanics Finset NonGaussian Stress.Fixed
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

/-- The reference cube for each resampled wall. -/
def cube (x : Site) (r : ℕ) := StatisticalMechanics.move x (box (4*r))

/-- A common bound on separated positive readings under the true law
and under any free law containing their reference cubes. -/
structure Cuts (ν : ProbabilityMeasure Ω) (H : ℝ) : Prop where
  one : 1 ≤ H
  bound : ∀ {n : ℕ} (o : Fin n → Site) (r : Fin n → ℕ) (f : Fin n → Observable),
    (∀ i, 1 ≤ r i) → Pairwise (fun i j => Disjoint (cube (o i) (r i)) (cube (o j) (r j))) →
    (∀ i, Local (o i) (r i) (f i)) →
    (∫ σ, ∏ i, f i σ ∂ν.toMeasure) ≤ H^n * ∏ i, cost (o i) (r i) (f i) ∧
    ∀ V : Finset Site, (∀ i, cube (o i) (r i) ⊆ V) →
      (∫ σ, ∏ i, f i σ ∂(free V).toMeasure) ≤ H^n * ∏ i, cost (o i) (r i) (f i)

theorem cuts : ∃ H, ∀ {ν : ProbabilityMeasure Ω}, IsFreeBoundaryState betaChi ν → Cuts ν H := by
  obtain ⟨A,hA,ha⟩ := Network.Box.measurable_law
  obtain ⟨B,hB,hb⟩ := Network.Box.measurable_product
  refine ⟨max A B,fun {ν} hν => ⟨hA.trans (le_max_left _ _),?_⟩⟩
  intro n o r f hr hd hf
  have he : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => StatisticalMechanics.move (o i) (box (4*r i))) :=
    fun _ _ _ _ h => hd h
  have hp : 0 ≤ ∏ i, cost (o i) (r i) (f i) :=
    prod_nonneg fun i _ => (hf i).cost_nonneg
  constructor
  · have h := ha hν univ o r (fun i _ => hr i) he f
      (fun i _ => (hf i).bounded.1) (fun i _ => (hf i).nonneg)
      (fun i _ => (hf i).upper) (fun i _ => (hf i).support)
    rw [card_univ,Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hA) (le_max_left _ _) _) hp)
  · intro V hV
    have h := hb univ o r (V := V) (fun i _ => hr i) he (fun i _ => hV i) f
      (fun i _ => (hf i).bounded.1) (fun i _ => (hf i).nonneg)
      (fun i _ => (hf i).upper) (fun i _ => (hf i).support)
    rw [card_univ,Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hB) (le_max_right _ _) _) hp)

variable {ν : ProbabilityMeasure Ω} {H : ℝ} {x y z : Site} {r s t : ℕ} {F G J : Observable}

theorem Cuts.single (h : Cuts ν H) (hr : 1 ≤ r) (hf : Local x r F) :
    (∫ σ, F σ ∂ν.toMeasure) ≤ H * cost x r F := by
  have hh := (h.bound (n := 1) (fun _ => x) (fun _ => r) (fun _ => F) (fun _ => hr)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => hf)).1
  simpa only [Fintype.prod_unique,pow_one] using hh

theorem Cuts.pair (h : Cuts ν H) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hd : Disjoint (cube x r) (cube y s)) (hf : Local x r F) (hg : Local y s G) :
    (∫ σ, F σ * G σ ∂ν.toMeasure) ≤ H^2 * (cost x r F * cost y s G) ∧
    ∀ V : Finset Site, cube x r ⊆ V → cube y s ⊆ V →
      (∫ σ, F σ * G σ ∂(free V).toMeasure) ≤ H^2 * (cost x r F * cost y s G) := by
  have hh := h.bound ![x,y] ![r,s] ![F,G] (by
    intro i; fin_cases i; exact hr; exact hs) (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hij rfl).elim) (by intro i; fin_cases i; exact hf; exact hg)
  simp only [Fin.prod_univ_two] at hh
  refine ⟨hh.1,fun V hx hy => hh.2 V ?_⟩
  intro i
  fin_cases i
  · exact hx
  · exact hy

theorem Cuts.triple (h : Cuts ν H) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hxy : Disjoint (cube x r) (cube y s)) (hxz : Disjoint (cube x r) (cube z t))
    (hyz : Disjoint (cube y s) (cube z t))
    (hf : Local x r F) (hg : Local y s G) (hj : Local z t J) :
    (∫ σ, F σ * G σ * J σ ∂ν.toMeasure) ≤ H^3 * (cost x r F * cost y s G * cost z t J) := by
  have hh := (h.bound ![x,y,z] ![r,s,t] ![F,G,J] (by
    intro i; fin_cases i; exact hr; exact hs; exact ht) (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hxy
      · exact hxz
      · exact hxy.symm
      · exact (hij rfl).elim
      · exact hyz
      · exact hxz.symm
      · exact hyz.symm
      · exact (hij rfl).elim) (by intro i; fin_cases i; exact hf; exact hg; exact hj)).1
  simp only [Fin.prod_univ_three] at hh
  exact hh

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
