module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Move

/-! Separation from the labels in the same group. Moving a strip removes one condition
from the definition of the group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

/-- To test free movement along `n`, compare only labels in all of the same strips. -/
def Clear (D : Finset ι) (x : ι → Site) (i : ι) (n : Normal) (v : ℕ)
    (L : List (Finset ι)) : Prop :=
  ∀ j ∈ D, j ≠ i → (∀ U ∈ L, j ∈ U) → (v:ℤ) ≤ |n.ht (x i) - n.ht (x j)|

/-- The common shift of a strip can be chosen so every outside label is now separated. -/
theorem Clear.spacing {L : List (Finset ι)} (h : Clear D x i n v (U :: L))
    (hi : i ∈ U) (hn : IsFace n) (hv : 0 < v) (K : ℕ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2 * v * (#D * K + 1) ∧ ∀ l ∈ range K,
      Clear D (relocate U (step q l • ray) x) i n v L := by
  obtain ⟨q,hq,hq',he⟩ := exists_nodes D (fun _ => n) x (fun _ => x i) (fun _ _ => hn) hv K
  refine ⟨q,hq,hq',fun l hl j hj hji hjL => ?_⟩
  rw [relocate, relocate, ite_eq_left hi]
  by_cases hju : j ∈ U
  · rw [ite_eq_left hju, map_add, map_add, add_sub_add_right_eq_sub]
    exact h j hj hji fun V hV => (List.mem_cons.1 hV).elim (fun hv => hv.symm ▸ hju) (hjL V)
  · rw [ite_eq_right hju]
    exact he j hj l hl

/-- A bound at every configuration of independent translations in which the target
is separated from its entire block. -/
def Stable (ν : ProbabilityMeasure (SpinConfiguration N)) (D : Finset ι) (x : ι → Site)
    (X : ι → SpinConfiguration N → ℝ) (i : ι) (n : Normal) (v : ℕ) (M : ℝ) : Prop :=
  ∀ z : ι → Site, Clear D (x + z) i n v [] →
    |moment ν D (fun j σ => X j (Cumulant.Model.move (z j) σ))| ≤ M

variable {M : ℝ}

omit [DecidableEq ι] in
theorem Stable.bound (h : Stable ν D x X i n v M) (hc : Clear D x i n v []) :
    |moment ν D X| ≤ M := by
  simpa only [Pi.zero_apply, move_zero] using h 0 (by rwa [add_zero])

theorem Stable.translate (h : Stable ν D x X i n v M) (U : Finset ι) (z : Site) :
    Stable ν D (relocate U z x) (translate U z X) i n v M := by
  intro t ht
  let u := fun j => if j ∈ U then z + t j else t j
  have he : x + u = relocate U z x + t := by
    funext j
    simp only [Pi.add_apply, u, relocate]
    split <;> simp only [add_assoc]
  have hf (j : ι) (σ : SpinConfiguration N) :
      Merge.translate U z X j (Cumulant.Model.move (t j) σ) =
      X j (Cumulant.Model.move (u j) σ) := by
    simp only [Merge.translate, u]
    split
    · exact congrArg (X j) (funext fun y => congrArg σ (add_assoc y z (t j)))
    · rfl
  simpa only [hf] using h u (by rwa [he])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
