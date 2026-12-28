module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Space
import Mathlib.Tactic.Positivity

/-! The reserve obtained by changing the table weight, for the
actual and stationary readings and each fixed homogeneous coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

open Asymptotics Real Filter Finset

variable {Ω ι T R : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {X : Space Ω T R}
    {l : Filter ι} {a : ι → ℝ} {v : ι → T} {d K L : ℝ}

/-- A positive margin in the graph weight at a given actual degree.
No uniformity in the degree is required. -/
def Decay (l : Filter ι) (X : Space Ω T R) (v : ι → T) : Prop :=
  ∃ d > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, ‖X.read x (v s)‖ ≤ K * exp (-d * X.size x)

theorem Decay.bounded (h : Decay l X v) : v =O[l] fun _ => (1:ℝ) := by
  obtain ⟨d,hd,K,hK,he⟩ := h
  apply IsBigO.of_bound K
  filter_upwards [he] with s hs
  rw [norm_one, mul_one]
  refine X.norming _ _ hK fun x => (hs x).trans ?_
  exact mul_le_of_le_one_right hK (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (X.nonneg x)))

theorem Space.exterior {z : T} (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hz : ∀ x, ‖X.read x z‖ ≤ K * exp (-d * X.size x)) (L : ℝ) :
    ‖X.mask L z - z‖ ≤ K * exp (-d * L) := by
  apply X.norming _ _ (by positivity)
  intro x
  rw [map_sub, X.project]
  split
  · rw [sub_self, norm_zero]
    positivity
  · rw [zero_sub, norm_neg]
    exact (hz x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (le_of_not_ge ‹¬ X.size x ≤ L›) (neg_nonpos.mpr hd))) hK)

theorem Decay.reserve (h : Decay l X v) (a : ι → ℝ) :
    Reserve l a (fun B s => X.cut a B s (v s) - v s) := by
  obtain ⟨d,hd,K,hK,he⟩ := h
  refine ⟨d, hd, Eventually.of_forall fun B => IsBigO.of_bound K ?_⟩
  filter_upwards [he] with s hs
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact Space.exterior hd.le hK hs _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {raw : ι → FormalMultilinearSeries ℝ E T}

theorem bounded_coeff (h : ∀ i, Decay l (X.degree E i) (fun s => raw s i)) :
    BoundedCoeff l raw := fun i => (h i).bounded

theorem exterior_coeff (h : ∀ i, Decay l (X.degree E i) (fun s => raw s i))
    (a : ι → ℝ) (i : ℕ) :
    Reserve l a (fun B s => restrict (X.cut a B) raw s i - raw s i) :=
  (h i).reserve a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
