module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Free

/-! Express the two-sided integral as a single moment on a disjoint sum.
The reflected factor also contains the smoothing error of the target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant
open Cumulant.Model (sites Param IsFace Apart kernel)
open Mirror.Merge (radius Reads Levels)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {p : ℤ} {P : Param} {l r k q : ℕ} {i : ι} {D : Finset ι}

open Mirror.Merge (padded probe probeCap mass)

def sides {α : Type} [Zero α] (X Y : ι → α) : Option (ι ⊕ ι) → α :=
  fun j => j.elim 0 (Sum.elim X Y)

def across (p : ℤ) (X Y : ι → SpinConfiguration N → ℝ) :=
  sides X (fun j σ => Y j (flip p σ))

theorem side_prod (X Y : ι → ℝ) :
    ∏ u ∈ others i D, sides X Y u = (∏ j ∈ D, X j) * ∏ j ∈ insert i D, Y j := by
  rw [others,prod_union other_disjoint,prod_map,prod_map]
  rfl

theorem across_prod (p : ℤ) (X Y : ι → SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    (∏ u ∈ others i D, across p X Y u σ) = (∏ j ∈ D, X j σ) *
      ∏ j ∈ insert i D, Y j (flip p σ) := by
  rw [others,prod_union other_disjoint,prod_map,prod_map]
  rfl

variable {X Y : ι → SpinConfiguration N → ℝ} {B H : ι → ℝ} {u : ℕ}

theorem across_reads (hx : Reads D x r X B) (hy : Reads (insert i D) x u Y H) (hru : r ≤ u)
    (p : ℤ) :
    Reads (others i D) (padded (pairSite p x)) u (across p X Y) (sides B H) := by
  constructor
  · intro j hj
    rcases mem_union.mp hj with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact (hx.field a ha).mono (Model.sites_mono (ball_mono _ hru)) le_rfl
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    exact flip_site (hy.field a ha) p
  intro j hj σ
  rcases mem_union.mp hj with h|h
  · obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    exact hx.bound a ha σ
  obtain ⟨a,ha,rfl⟩ := mem_map.mp h
  exact hy.bound a ha (flip p σ)

theorem probed (hi : i ∉ D) (θ : Site →₀ ℝ) (F : SpinConfiguration N → ℝ)
    (X : ι → SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    (∏ j ∈ insert i D, probe i θ F X j σ) =
      (F σ - avg Model.move θ F σ) * ∏ j ∈ D, X j σ := by
  rw [prod_insert hi, probe,ite_eq_left rfl]
  exact congrArg _ (prod_congr rfl fun j hj => ite_eq_right (show j ≠ i from fun he => hi (he ▸ hj)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
