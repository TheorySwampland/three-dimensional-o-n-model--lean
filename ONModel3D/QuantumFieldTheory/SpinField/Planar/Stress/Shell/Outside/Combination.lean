module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Pair

/-!
# A finite signed combination in the lower half-space
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

open ContactGrid (spinWord spinWord_bounded)
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

namespace Outside

variable {m : ℕ} {n : ℕ → ℕ} {c : Part} {Z : Gap.Local c n}
    {G : ScalarStressKernel 2 (Fin 2)} {p : ℝ} {y : Config 2 (m+1)}

open Plane (Atom form push)
open Transfer (reflect)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)

variable {ι : Type} [Fintype ι]

def combine (z : Spacing → Spacing) (k : ℕ) (a : ι → Atom) : Observable :=
  fun σ => ∑ i, (a i).coeff * test z k (a i) σ

theorem combine_bounded (z : Spacing → Spacing) (k : ℕ) (a : ι → Atom) :
    IsBoundedObservable (combine z k a) :=
  IsBoundedObservable.sum (fun i σ => (a i).coeff * test z k (a i) σ)
    (fun i => (test_bounded z k (a i)).smul _)

theorem combine_local (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (a : ι → Atom) :
    ∀ᶠ k in atTop, ∃ U : Set Site, U.Finite ∧ U ⊆ {v | (Normal.axis 2).ht v ≤ level k} ∧
      IsLocalL2 ν.toMeasure U (combine z k a) := by
  filter_upwards [eventually_all.mpr fun i => grid_below (a i)] with k hk
  obtain ⟨hm, C, hC⟩ := combine_bounded z k a
  refine ⟨⋃ i, Set.range (grid k (a i).point), Set.finite_iUnion (fun i => Set.finite_range _),
    ?_, hm, MemLp.of_bound hm.aestronglyMeasurable C (.of_forall fun σ =>
      (Real.norm_eq_abs _).trans_le (hC σ)), ?_⟩
  · intro v hv
    obtain ⟨i, j, rfl⟩ := Set.mem_iUnion.mp hv
    exact hk i j
  · intro σ τ he
    refine Finset.sum_congr rfl fun i _ => congrArg ((a i).coeff * ·) ?_
    unfold test spinWord
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [he _ (Set.mem_iUnion.mpr ⟨i, Set.mem_range_self j⟩)]

theorem combine_square (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (k : ℕ) (a : ι → Atom) :
    reflect (Normal.axis 2) ν.toMeasure (level k) (combine z k a) (combine z k a) =
      ∑ i, ∑ j, (a i).coeff * (a j).coeff *
        reflect (Normal.axis 2) ν.toMeasure (level k) (test z k (a j)) (test z k (a i)) := by
  let θ := (Normal.axis 2).mirror (level k)
  let F (i j : ι) : Observable := fun σ => test z k (a j) σ * test z k (a i) (σ ∘ θ)
  have hi (i j : ι) : Integrable (F i j) ν.toMeasure :=
    ((test_bounded z k (a j)).mul ((test_bounded z k (a i)).reindex θ)).integrable ν
  have he (σ : SpinConfiguration 2) : combine z k a σ * combine z k a (σ ∘ θ) =
      ∑ i, ∑ j, (a i).coeff * (a j).coeff * F i j σ := by
    rw [mul_comm, combine, combine, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold F; ring
  change (∫ σ, combine z k a σ * combine z k a (σ ∘ θ) ∂ν.toMeasure) = _
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    fun j _ => (hi i j).const_mul ((a i).coeff * (a j).coeff))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hi i j).const_mul ((a i).coeff * (a j).coeff))]
  simp only [integral_const_mul]
  rfl

theorem combine_limit (hk : HasSpinKernelLimit ν z K 4) (Δ : ℝ) (a : ι → Atom) :
    Tendsto (fun k => reflect (Normal.axis 2) ν.toMeasure (level k)
      (combine z k a) (combine z k a)) atTop
      (𝓝 (form (magneticExtension K) Δ (push Δ a) a)) := by
  simp only [combine_square]
  exact tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => pair_limit hk Δ (a i) (a j)

theorem combine_pairing (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (k : ℕ) (a : ι → Atom) {Y : Observable}
    (hy : IsBoundedObservable Y) :
    Gap.pairing ν (combine z k a) Y =
      ∑ i, (a i).coeff * Gap.pairing ν (test z k (a i)) Y := by
  have hi (i : ι) := ((test_bounded z k (a i)).mul hy).integrable ν
  simp only [Gap.pairing, combine, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (a i).coeff)]
  simp only [integral_const_mul]

end Outside


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
