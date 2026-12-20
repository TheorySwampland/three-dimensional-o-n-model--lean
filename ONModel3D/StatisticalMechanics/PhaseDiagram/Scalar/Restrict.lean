module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Box
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import NonzeroQFT.GriffithsRestriction

/-! Restricting the free weight and an interior bond word to the
smaller box, continuity/scalar-phase/README.md, §1.3 and §2.3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig sum_pullbackBoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

def core (r : ℕ) : Finset LatticeBond := (bonds r).filter (internal r)

theorem mem_core {r : ℕ} {e : LatticeBond} : e ∈ core r ↔ internal r e :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨internal_mem h, h⟩⟩

theorem core_mono : Monotone core := by
  intro r R h e he
  have hs : box r ⊆ box R := (monotone_nat_of_le_succ Pressure.box_succ) h
  exact mem_core.mpr ⟨hs (mem_core.mp he).1, hs (mem_core.mp he).2⟩

theorem core_restrict {r R : ℕ} (h : r ≤ R) (β : ℝ) {D : Finset LatticeBond}
    (hd : D ⊆ core r) :
    expectation (core r) (term R) (fun _ => β) (∑ e ∈ D, term R e) =
      expectation (core r) (term r) (fun _ => β) (∑ e ∈ D, term r e) := by
  have hs : box r ⊆ box R := (monotone_nat_of_le_succ Pressure.box_succ) h
  let u : BoxSite r ↪ BoxSite R :=
    ⟨fun x => ⟨x.val, hs x.property⟩,
      fun _ _ he => Subtype.ext (congrArg (fun a : BoxSite R => a.val) he)⟩
  obtain ⟨c,hc,hf⟩ := sum_pullbackBoxConfig u
  have ht (σ : BoxConfig R) (e : LatticeBond) (he : e ∈ core r) :
      monomial (term R e) σ = monomial (term r e) (σ ∘ u) := by
    obtain ⟨ha,hb⟩ := mem_core.mp he
    rw [term, term, monomial_add, monomial_add, mono_atom (hs ha), mono_atom (hs hb),
      mono_atom ha, mono_atom hb]
    rfl
  have hw (σ : BoxConfig R) : boltzmann (core r) (term R) (fun _ => β) σ =
      boltzmann (core r) (term r) (fun _ => β) (σ ∘ u) := by
    unfold boltzmann
    exact congrArg Real.exp (Finset.sum_congr rfl fun e he => congrArg (β * ·) (ht σ e he))
  have hn (A : Finset LatticeBond) (ha : A ⊆ core r) :
      numerator (core r) (term R) (fun _ => β) (∑ e ∈ A, term R e) =
        c * numerator (core r) (term r) (fun _ => β) (∑ e ∈ A, term r e) := by
    unfold numerator
    refine Eq.trans ?_ (hf fun τ => boltzmann (core r) (term r) (fun _ => β) τ *
      monomial (∑ e ∈ A, term r e) τ)
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hw, monomial_sum, monomial_sum, Finset.prod_congr rfl fun e he => ht σ e (ha he)]
  have hz := hn ∅ (Finset.empty_subset _)
  rw [Finset.sum_empty, Finset.sum_empty] at hz
  rw [expectation, hn D hd, hz, mul_div_mul_left _ _ hc.ne']
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
