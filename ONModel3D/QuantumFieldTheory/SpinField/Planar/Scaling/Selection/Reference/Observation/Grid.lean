module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tilt
import Mathlib.Tactic.Linarith

/-! The compact hidden sample is the joint array of bounded local
readings of one actual magnetic field. The tuning variables are a
zero-source coefficient and a continuous linear coefficient at each
cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation

open MeasureTheory Finset

structure Grid (n : ℕ) (I : Type*) where
  read : Fin n → I → Field 2 → ℝ
  continuous : ∀ i j, Continuous (read i j)
  B : ℝ
  bound : ∀ i j ω, |read i j ω| ≤ B

namespace Grid

variable {n : ℕ} {I : Type*} (G : Grid n I)

abbrev Box := Fin n → I → Set.Icc (-G.B) G.B

def sample (ω : Field 2) : G.Box := fun i j => ⟨G.read i j ω, abs_le.mp (G.bound i j ω)⟩

theorem continuous_sample : Continuous G.sample :=
  continuous_pi fun i => continuous_pi fun j => (G.continuous i j).subtype_mk _

theorem continuous_cell (i : Fin n) (j : I) :
    Continuous (fun x : G.Box => (x i j).val) :=
  continuous_subtypeVal.comp ((continuous_apply j).comp (continuous_apply i))

variable [Fintype I]

def size (c : I → ℝ) := ∑ j, G.B * |c j|

def apply (i : Fin n) (x : G.Box) (c : I → ℝ) := ∑ j, (x i j).val * c j

theorem estimate (i : Fin n) (x : G.Box) (c : I → ℝ) : |G.apply i x c| ≤ G.size c := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (x i j).property) (abs_nonneg _)

def weight (b : Fin n → I → ℝ) (i : Fin n) (x : G.Box) := 1 + G.apply i x (b i)

def response (L : Fin n → I → Field 2) (i : Fin n) (x : G.Box) : Field 2 :=
  ∑ j, (x i j).val • L i j

theorem response_eval (L : Fin n → I → Field 2) (i : Fin n) (x : G.Box) (f : SpinTest 2) :
    G.response L i x f = G.apply i x (fun j => L i j f) := by
  rw [response, sum_apply]
  rfl

theorem response_bound (L : Fin n → I → Field 2) (i : Fin n) (x : G.Box) (f : SpinTest 2) :
    |G.response L i x f| ≤ G.size (fun j => L i j f) := by
  rw [G.response_eval]
  exact G.estimate _ _ _

variable (μ : FieldLaw 2) (b : Fin n → I → ℝ) (L : Fin n → I → Field 2)
    (hs : ∀ i, G.size (b i) ≤ 1/2)

include hs in
theorem lower (i : Fin n) (x : G.Box) : 1/2 ≤ G.weight b i x := by
  unfold weight
  linarith only [(abs_le.mp ((G.estimate i x (b i)).trans (hs i))).1]

/-- The push-forward retains every correlation between different
cells. Positivity holds on the whole coordinate box. -/
def tilt : Tilt G.Box where
  size := n
  base := μ.map G.sample
  weight := G.weight b
  positive i x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (G.lower b hs i x)
  continuous_weight i := continuous_const.add (continuous_finsetSum _ fun j _ =>
    (G.continuous_cell i j).mul continuous_const)
  response := G.response L
  continuous_response i := continuous_finsetSum _ fun j _ =>
    (G.continuous_cell i j).smul continuous_const

/-- The generating polynomial is computed directly in the original
field probability, with an affine perturbation at each cell. -/
theorem partition (f : SpinTest 2) :
    (G.tilt μ b L hs).partition f =
      ∫ ω, ∏ i, (1 + ∑ j, G.read i j ω * (b i j + L i j f)) ∂μ.toMeasure := by
  let T := G.tilt μ b L hs
  have ht : T.base.toMeasure = μ.toMeasure.map G.sample := rfl
  change (∫ x, T.product f x ∂T.base.toMeasure) = _
  rw [ht, integral_map G.continuous_sample.measurable.aemeasurable
    (T.continuous_product f).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ω => prod_congr rfl fun i _ => ?_)
  change Fin n at i
  change G.weight b i (G.sample ω) + G.response L i (G.sample ω) f = _
  rw [G.response_eval, weight, add_assoc]
  simp only [apply, sample, mul_add, sum_add_distrib]

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation
