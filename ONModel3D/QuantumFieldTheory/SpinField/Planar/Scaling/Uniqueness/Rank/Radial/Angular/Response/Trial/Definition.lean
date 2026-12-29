module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame

/-! Tensor products of separated test functions have support in the
open collision-free chart of the product domain. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response


open MeasureTheory Filter
open Critical QFTInfra.Foundation
open scoped Topology


variable {U : Set (Point 2)} {n : ℕ} {g : Fin n → RealTest}

def safe (U : Set (Point 2)) (n : ℕ) :=
  {z : Config 2 n | Function.Injective z ∧ ∀ i, z i ∈ U}

def tensor {n : ℕ} (g : Fin n → RealTest) (z : Config 2 n) := ∏ i, g i (z i)

structure Trial (U : Set (Point 2)) {n : ℕ} (g : Fin n → RealTest) : Prop where
  compact : ∀ i, HasCompactSupport ⇑(g i)
  inside : ∀ i, tsupport ⇑(g i) ⊆ U
  separated : Pairwise (fun i j => Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j)))

theorem tensor_continuous (g : Fin n → RealTest) : Continuous (tensor g) :=
  continuous_finsetProd _ fun i _ => (g i).continuous.comp (continuous_apply i)

theorem tensor_support {z : Config 2 n} (hz : z ∈ tsupport (tensor g)) (i : Fin n) :
    z i ∈ tsupport ⇑(g i) := by
  have hu : tsupport (tensor g) ⊆ {u : Config 2 n | u i ∈ tsupport ⇑(g i)} := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (continuous_apply i))
    intro w hw
    refine subset_tsupport _ ?_
    rw [Function.mem_support]
    exact fun he => hw (Finset.prod_eq_zero (Finset.mem_univ i) he)
  exact hu hz

theorem Trial.support (h : Trial U g) : tsupport (tensor g) ⊆ safe U n := by
  intro z hz
  refine ⟨?_,fun i => h.inside i (tensor_support hz i)⟩
  intro i j he
  by_contra hne
  exact Set.disjoint_left.mp (h.separated hne) (tensor_support hz i) (he.symm ▸ tensor_support hz j)

theorem safe_open (hU : IsOpen U) (n : ℕ) : IsOpen (safe U n) := by
  have he : safe U n = (⋂ i : Fin n, {z : Config 2 n | z i ∈ U}) ∩
      ⋂ i : Fin n, ⋂ j : Fin n, {z : Config 2 n | i ≠ j → z i ≠ z j} := by
    ext z
    simp only [safe,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact and_comm.trans (and_congr_right fun _ => by
      exact ⟨fun hz i j hij => hz.ne hij,fun hh i j h => by_contra fun h' => hh i j h' h⟩)
  rw [he]
  refine (isOpen_iInter_of_finite fun i => hU.preimage (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  by_cases hij : i = j
  · subst j
    simp
  simp only [ne_eq,hij,not_false_eq_true,true_implies]
  exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
