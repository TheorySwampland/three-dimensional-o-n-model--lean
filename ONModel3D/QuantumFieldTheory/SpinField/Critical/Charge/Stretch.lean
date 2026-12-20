module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Spectral

/-! Positive diagonal congruence of a cubic Hessian. For inactive
rows any strictly positive scaling is valid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open Matrix

variable {ι : Type} {A : Matrix ι ι ℝ} {s a : ι → ℝ}

def stretch (s : ι → ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (s i * s j) * A i j

theorem stretch_symm (ha : A.IsSymm) (s : ι → ℝ) : (stretch s A).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [stretch,of_apply,ha.apply i j,mul_comm (s j) (s i)]

theorem Linked.stretch (h : Linked A) (hs : ∀ i, 0 < s i) : Linked (Charge.stretch s A) :=
  h.of_same_support fun i j => (mul_pos_iff_of_pos_left (mul_pos (hs i) (hs j))).symm

variable [Fintype ι]

theorem stretch_mulVec (s : ι → ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (stretch s A *ᵥ x) i = s i * (A *ᵥ (s*x)) i := by
  simp only [stretch,mulVec,dotProduct,of_apply,Pi.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem stretch_form (s : ι → ℝ) (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    form (stretch s A) x y = form A (s*x) (s*y) := by
  unfold form
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stretch_mulVec,Pi.mul_apply]
  ring

omit [Fintype ι] in
theorem stretch_cancel (hs : ∀ i, 0 < s i) (x : ι → ℝ) : s * (x/s) = x :=
  funext fun i => mul_div_cancel₀ _ (hs i).ne'

theorem onePositive_of_stretch (hs : ∀ i, 0 < s i) (h : OnePositive (stretch s A)) :
    OnePositive A := by
  refine h.restrict (fun x => x/s) fun x y => ?_
  rw [stretch_form,stretch_cancel hs,stretch_cancel hs]

theorem onePositive_of_weighted_bound (hl : Linked A) (ha : A.IsSymm)
    (hn : ∀ i j, 0 ≤ A i j) (hs : ∀ i, 0 < s i) (hp : ∀ i, 0 < a i)
    (hu : ∀ i, (s i)^2 * (A *ᵥ a) i ≤ a i)
    (h2 : ∀ x, form A x x ≤ ∑ i, (s i)^2 * ((A *ᵥ x) i)^2) :
    OnePositive A := by
  refine onePositive_of_stretch hs (onePositive_normalized (hl.stretch hs) (stretch_symm ha s)
    (fun i j => mul_nonneg (mul_nonneg (hs i).le (hs j).le) (hn _ _))
    (b := a/s) (fun i => div_pos (hp i) (hs i)) ?_ ?_)
  · intro i
    rw [stretch_mulVec,stretch_cancel hs,Pi.div_apply,le_div_iff₀ (hs i)]
    linarith only [hu i]
  · intro x
    rw [stretch_form]
    refine (h2 _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [stretch_mulVec,← sq, mul_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
