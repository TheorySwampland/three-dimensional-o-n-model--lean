module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Colour
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Restrict

/-! A bond word is an even scalar spin observable. Both finite
volume laws give its Boolean monomial exactly. See scalar-phase/README.md
sections 1.1, 2.2 and 5.2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Ising
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (BoxConfig boxExteriorSpin boxExteriorWeight boxExteriorExpectation
    boxExteriorWeight_eq_bonds boxExteriorPartition_pos boxExteriorExpectation_one
    boxExteriorExpectation_zero boxExteriorSpin_of_mem boxExteriorSpin_of_notMem
    boxExteriorWeight_pos boxBondTarget boxExpectation localSpin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped InnerProductSpace

variable {β : ℝ} {r : ℕ} {x y z : Site} {ν μ : ProbabilityMeasure (SpinConfiguration 1)}

def moveEdge (z : Site) : LatticeBond ≃ LatticeBond :=
  Equiv.prodCongr (Equiv.addLeft z) (Equiv.refl _)

def moveEdges (z : Site) (D : Finset LatticeBond) := D.map (moveEdge z).toEmbedding

def word (D : Finset LatticeBond) : Test := ∏ e ∈ D, bondValue 1 e

theorem word_apply (D : Finset LatticeBond) (σ : Spins) :
    word D σ = ∏ e ∈ D, bondValue 1 e σ := ContinuousMap.prod_apply ..

theorem word_abs (D : Finset LatticeBond) (σ : Spins) : |word D σ| = 1 := by
  rw [word_apply,Finset.abs_prod]
  exact Finset.prod_eq_one fun e _ => bond_abs e σ

theorem moveEdge_apply (z : Site) (e : LatticeBond) : moveEdge z e = (z+e.1,e.2) := rfl

theorem moveEdge_target (z : Site) (e : LatticeBond) :
    target (moveEdge z e) = z + target e := add_assoc z e.1 _

theorem moveEdge_bond (z : Site) (e : LatticeBond) (σ : Spins) :
    bondValue 1 (moveEdge z e) σ = bondValue 1 e (shift z σ) := by
  rw [bondValue_apply,moveEdge_target,bondValue_apply]
  rfl

theorem word_move (z : Site) (D : Finset LatticeBond) (σ : Spins) :
    word (moveEdges z D) σ = word D (shift z σ) := by
  rw [word_apply,word_apply,moveEdges,Finset.prod_map]
  exact Finset.prod_congr rfl fun e _ => moveEdge_bond _ _ _

theorem eventually_core (D : Finset LatticeBond) : ∀ᶠ r in atTop, D ⊆ core r := by
  change ∀ᶠ r in atTop, ∀ e ∈ D, e ∈ core r
  refine (eventually_all_finset _).mpr fun e _ => ?_
  filter_upwards [eventually_subset_box {e.1,target e}] with r hr
  exact mem_core.mpr ⟨hr (by simp),hr (by simp)⟩

theorem eventually_disjoint (E D : Finset LatticeBond) :
    ∀ᶠ z in cofinite, Disjoint E (moveEdges z D) := by
  have h : ∀ᶠ z in cofinite, ∀ e ∈ E, ∀ d ∈ D, z ≠ e.1-d.1 := by
    refine (eventually_all_finset _).mpr fun e _ =>
      (eventually_all_finset _).mpr fun d _ => ?_
    exact eventually_cofinite_ne _
  filter_upwards [h] with z hz
  refine Finset.disjoint_left.mpr fun e he hm => ?_
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hm
  exact hz _ he d hd (by simp [moveEdge_apply])

theorem fill_bond {e : LatticeBond} (he : e ∈ core r) (σ : Spins) (η : BoxConfig r) :
    bondValue 1 e (fillRegion (box r) σ (patternEquiv (box r) η)) =
      monomial (term r e) η := by
  rw [← pair_bond]
  exact fill_pair (mem_core.mp he).1 (mem_core.mp he).2 σ η

theorem fill_word {D : Finset LatticeBond} (hd : D ⊆ core r) (σ : Spins) (η : BoxConfig r) :
    word D (fillRegion (box r) σ (patternEquiv (box r) η)) =
      monomial (∑ e ∈ D, term r e) η := by
  rw [word_apply,monomial_sum]
  exact Finset.prod_congr rfl fun e he => fill_bond (hd he) σ η

theorem vol_word (b : Colour) (β : ℝ) {D : Finset LatticeBond} (hd : D ⊆ core r) :
    readings (vol b β r) (word D) =
      expectation (bonds r) (term r) (strength b r β) (∑ e ∈ D, term r e) :=
  vol_monomial b r β _ _ (fill_word hd _)

theorem vol_word_mul (b : Colour) (β : ℝ) {D E : Finset LatticeBond}
    (hd : D ⊆ core r) (he : E ⊆ core r) :
    readings (vol b β r) (word D * word E) = expectation (bonds r) (term r)
      (strength b r β) ((∑ e ∈ D, term r e) + ∑ e ∈ E, term r e) :=
  vol_monomial b r β _ _ fun η => by
    rw [ContinuousMap.mul_apply,fill_word hd,fill_word he,monomial_add]

theorem free_expectation (r : ℕ) (β : ℝ) (p : Index r) :
    expectation (bonds r) (term r) (strength false r β) p =
      expectation (core r) (term r) (fun _ => β) p := by
  have h : boltzmann (bonds r) (term r) (strength false r β) =
      boltzmann (core r) (term r) (fun _ => β) := by
    funext η
    simp only [boltzmann,core,strength_false,Finset.sum_filter,ite_mul,zero_mul]
  simp only [expectation,numerator,h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
