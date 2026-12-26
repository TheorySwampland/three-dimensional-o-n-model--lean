module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Mass
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity.Estimate

/-! The selector bound on a fixed region of coarse cells. A positive lower bound
for the two-point function there is tested against the magnetic square over precisely
the same region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Mark Capacity
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {D b g₀ k : ℕ} {U : Finset Cell} {c α : ℝ} {L : Filter (ℕ × ℕ)}

theorem mass_lower (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hα : 0 < α)
    (hL : L ≤ State.lattice) (hU : U ⊆ cube D g₀)
    (hf : ∀ᶠ a in L, Floor i j ν g₀ U a.1 c) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in refineLimit, ∀ᶠ a in L, size g₀ U ^ 2 * c - ε ≤
      (reading h hij hα D g₀ U k t a).law.real Set.univ := by
  have h1 := ((bulk_limit k g₀ U id).mul (bulk_limit k g₀ U mirror)).mul_const c
  rw [← sq] at h1
  filter_upwards [h1.eventually (lt_mem_nhds (sub_lt_self _ hε)), fill_limit hU k,
    tendsto_mesh.eventually (eventually_ge_atTop g₀)] with t ht ht' hg
  let P := t.cells k g₀ U
  let A := size g₀ U ^ 2 * c - ε
  have h2 : ∀ᶠ R in atTop,
      A < (∑ x ∈ P, fill D t.g x R) * (∑ x' ∈ P, fill D t.g (mirror x') R) * c :=
    ((ht'.1.mul ht'.2).mul_const c).eventually (lt_mem_nhds ht)
  have h3 : ∀ᶠ a in State.lattice, Floor i j ν g₀ U a.1 c →
      A ≤ (reading h hij hα D g₀ U k t a).law.real Set.univ := by
    refine State.lattice_iff.mpr (h2.mono fun R hR => ?_)
    by_cases hF : Floor i j ν g₀ U R c
    · exact ((mass_limit h hij D R t.g P).eventually (le_mem_nhds
        (hR.trans_le (value_ge hF hg (t.cells_sub k g₀ U) D)))).mono fun _ hm _ => hm
    · exact .of_forall fun _ h => absurd h hF
  exact hf.mp (h3.filter_mono hL)

/-- The permutation limits with the mixed magnetic projection at every fixed box
and every fixed positive distance from the plane. -/
def HasSoup (h : Threshold.BoundaryState β ν) (i j : Fin N) (L : Filter (ℕ × ℕ)) (α : ℝ) : Prop :=
  ∀ D b : ℕ, ∃ (H : ℕ → ℝ) (T : Soup α H D b), Factorial H ∧ Converges h i j D L T.mass

theorem upper [NeBot L] (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hh : Hit.TubeBound h i j) (hL : L ≤ State.lattice)
    (hc : Tendsto (fun A => Chain.coefficient i j ν A.1) L (𝓝 α))
    (ht : HasSoup h i j L α) (hb : b ≤ g₀) (hU : U ⊆ half D b g₀) (h0 : U.Nonempty)
    (hf : ∀ᶠ a in L, Floor i j ν g₀ U a.1 c) :
    size g₀ U ^ 2 * c ≤ α ^ 2 * (core_square g₀ U).toReal := by
  obtain ⟨H, T, hH, hT⟩ := ht D b
  let data : Law.Circles T g₀ U (size g₀ U ^ 2 * c) L := {
    read := reading h hij T.pos D g₀ U
    moment := hT.moment hij hb hU
    mass := fun k _ _ hε => mass_lower h hij T.pos hL
      (hU.trans (filter_subset _ _)) hf k hε
    hit := fun k hk κ ε hκ _ hε => hit_upper h hij hh hL hc T.pos hb hU k hk κ ε hκ hε }
  exact data.mass_le hb hU (core_pos hb hU h0) hH

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel
end
