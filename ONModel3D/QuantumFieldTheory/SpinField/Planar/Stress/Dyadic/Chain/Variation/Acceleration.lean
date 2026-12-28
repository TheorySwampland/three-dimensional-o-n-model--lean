module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Signal

/-!
# The same-sensor term

The quadratic cross term from the Gaussian likelihood is symmetric.
The antisymmetric part comes entirely from the two ordered velocity
derivatives of the window.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation

variable {I Ω : Type*} [Fintype I] [TopologicalSpace Ω]
    {x : I → Point 2} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Label → Fin 2 → Ω → ℝ} {h : WindowData x S V}

structure Acceleration (h : WindowData x S V) where
  change : I → Label → Label → Fin 2 → C(Ω, ℝ)
  commute : ∀ i a b j, change i b a j - change i a b j =
    h.drive i (bracket (probe a) (probe b)) j

namespace Acceleration

variable (U : Acceleration h)

def residual (S : I × Fin 2 → Ω → ℝ) (hS : ∀ t, Continuous (S t))
    (y : I × Fin 2 → ℝ) (i : I) (j : Fin 2) : C(Ω, ℝ) :=
  ⟨fun ω => y (i, j) - S (i, j) ω, continuous_const.sub (hS _)⟩

def rate (y : I × Fin 2 → ℝ) (i : I) (a b : Label) : C(Ω, ℝ) :=
  (∑ j, residual S h.signal y i j * U.change i a b j) -
    (∑ j, h.drive i (probe a) j * h.drive i (probe b) j)

omit [Fintype I] in
theorem rate_commute (y : I × Fin 2 → ℝ) (i : I) (a b : Label) :
    U.rate y i b a - U.rate y i a b =
      h.localScore y i (bracket (probe a) (probe b)) := by
  have hs : (∑ j, h.drive i (probe b) j * h.drive i (probe a) j) =
      ∑ j, h.drive i (probe a) j * h.drive i (probe b) j :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [rate, rate, hs, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, U.commute]
  ext ω
  rw [ContinuousMap.sum_apply, h.localScore_apply]
  rfl

variable [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (ν : ProbabilityMeasure Ω) (y : I × Fin 2 → ℝ)

def same (i : I) (a b : Label) : ℝ := mean ν h.signal y (U.rate y i a b)

def neighbor (i k : I) (a b c : Label) : ℝ :=
  covariance (mean ν h.signal y) (U.rate y i a b) (h.localScore y k (probe c))

theorem same_commute (i : I) (a b : Label) :
    U.same ν y i b a - U.same ν y i a b =
      (Table.ofPosterior x ν S V y).read i (bracket (probe a) (probe b)) := by
  rw [same, same, ← map_sub, U.rate_commute, h.localScore_mean]

theorem neighbor_commute (i k : I) (a b c : Label) :
    U.neighbor ν y i k b a c - U.neighbor ν y i k a b c =
      (Table.ofPosterior x ν S V y).pairAt i k (bracket (probe a) (probe b)) (probe c) := by
  let E := covariance (mean ν h.signal y)
  have he := map_sub E (U.rate y i b a) (U.rate y i a b)
  rw [U.rate_commute] at he
  rw [← h.localScore_covariance]
  exact (congrArg (fun L : C(Ω, ℝ) →ₗ[ℝ] ℝ => L (h.localScore y k (probe c))) he).symm

open scoped Classical in
def ordered : Ordered (Table.ofPosterior x ν S V y) where
  double i j a b := (Table.ofPosterior x ν S V y).pairAt i j (probe a) (probe b) +
    if i = j then U.same ν y j a b else 0
  triple i j k a b c :=
    (Table.ofPosterior x ν S V y).tripleAt i j k (probe a) (probe b) (probe c) +
    (if i = j then U.neighbor ν y j k a b c else 0) +
    (if i = k then U.neighbor ν y k j a c b else 0)
  double_off i j hij a b := by simp [hij]
  triple_off i j k hij hik _ a b c := by simp [hij, hik]
  double_same j a b := by
    simp only [↓reduceIte]
    rw [Table.pairAt_swap _ j j (probe a) (probe b), add_sub_add_left_eq_sub, U.same_commute]
  triple_left j k hj a b c := by
    simp only [hj, ↓reduceIte, add_zero]
    rw [Table.tripleAt_swap _ j j k (probe a) (probe b), add_sub_add_left_eq_sub,
      U.neighbor_commute]
  triple_right j k hj a b c := by
    simp only [Ne.symm hj, ↓reduceIte, add_zero]
    rw [Table.tripleAt_outer _ k j k (probe a) (probe b) (probe c),
      add_sub_add_left_eq_sub, U.neighbor_commute, Table.pairAt_swap _ j k (probe b)]

theorem totalPair (j : I) (a b : Label) :
    (U.ordered ν y).totalPair j a b =
      covariance (mean ν h.signal y) (h.totalScore y (probe a)) (h.localScore y j (probe b)) +
        mean ν h.signal y (U.rate y j a b) := by
  classical
  simp only [Ordered.totalPair, ordered, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, WindowData.totalScore, map_sum, LinearMap.sum_apply,
    h.localScore_covariance, same]

theorem totalTriple (j k : I) (a b c : Label) :
    (U.ordered ν y).totalTriple j k a b c =
      cumulant (mean ν h.signal y) (h.totalScore y (probe a))
        (h.localScore y j (probe b)) (h.localScore y k (probe c)) +
      covariance (mean ν h.signal y) (U.rate y j a b) (h.localScore y k (probe c)) +
      covariance (mean ν h.signal y) (U.rate y k a c) (h.localScore y j (probe b)) := by
  classical
  simp only [Ordered.totalTriple, ordered, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, WindowData.totalScore, map_sum, LinearMap.sum_apply,
    h.localScore_cumulant, neighbor]

end Acceleration

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
