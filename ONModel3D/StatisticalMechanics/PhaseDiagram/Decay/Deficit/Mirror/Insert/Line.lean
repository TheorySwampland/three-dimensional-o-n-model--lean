module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert.Interpolate

/-! Uniform cost and cancellation order of the interpolation rule for a translated coarse pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert

open Finset

open Polynomial

variable {d K : ℕ} {b : ℝ} {a : ℤ → ℝ}

/-- The interpolation nodes and order are fixed independently of all spatial scales. -/
def mass (K d : ℕ) : ℝ :=
  1 + ∑ x ∈ shifts K, ∑ y ∈ shifts K, |matrix d x y|

theorem mass_ge (K d : ℕ) : 1 ≤ mass K d :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem row_mass (d : ℕ) {x : ℤ} (hx : x ∈ shifts K) :
    1 + ∑ y ∈ shifts K, |matrix d x y| ≤ mass K d :=
  add_le_add le_rfl (single_le_sum (f := fun x => ∑ y ∈ shifts K, |matrix d x y|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hx)

structure Line (K d : ℕ) (b : ℝ) (a : ℤ → ℝ) : Prop where
  size : ∑ x ∈ shifts K, |a x| ≤ b
  kill : ∀ e : ℕ, e < d → ∑ x ∈ shifts K, a x * (x:ℝ)^e = 0

theorem Line.cancels (h : Line K d b a) (w : ℕ) :
    Source.Cancels (8*w*K) d b (coarseWeight K w a) := by
  exact line_cancel (fun _ hm => node_axis_mem w hm) (by simpa [shifts] using h.size)
    (fun e he => by simpa [shifts] using h.kill e he)

theorem line_remainder (hd : d ≤ K) (hb : 1 ≤ b) {x : ℤ} (hx : x ∈ shifts K) :
    Line K d (b * mass K d) (remainder (matrix d) x) := by
  constructor
  · refine (sum_le_sum fun y (_ : y ∈ shifts K) =>
      abs_sub (if x = y then (1:ℝ) else 0) (matrix d x y)).trans ?_
    rw [sum_add_distrib]
    have he : ∑ y ∈ shifts K, |if x = y then (1:ℝ) else 0| = 1 := by
      rw [sum_eq_single_of_mem x hx]
      · simp
      · intro y _ h
        simp [Ne.symm h]
    rw [he]
    exact (row_mass d hx).trans (le_mul_of_one_le_left (zero_le_one.trans (mass_ge _ _)) hb)
  · intro e he
    simp only [remainder, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, ite_eq_left hx, reproduce hd x he, sub_self]

variable {ι : Type}

def coarseRule (h : Shift K b a) (hd : d ≤ K) (w g : ι → ℕ) : Rule ι ℤ where
  nodes _ := shifts K
  weight _ := a
  allows _ := Line K d (b * mass K d)
  gain i := b * mass K d * (Source.gain * (8*w i*K:ℕ) / g i) ^ d
  fee _ := b * mass K d
  own _ := ⟨h.bound.trans (le_mul_of_one_le_right (zero_le_one.trans h.one_le) (mass_ge _ _)),
    fun e he => h.kill e (he.trans_le hd)⟩
  nonneg i := by
    have := h.one_le
    have := mass_ge K d
    unfold Source.gain
    positivity
  one _ := one_le_mul_of_one_le_of_one_le h.one_le (mass_ge K d)

theorem coarse_split (h : Shift K b a) (hd : 1 ≤ d) (hK : 2*d ≤ K)
    (w g : ι → ℕ) (i : ι) :
    Split (coarseRule h (show d ≤ K by omega) w g) i (matrix d) := by
  refine ⟨fun _ hx => line_remainder (by omega) h.one_le hx,
    fun x _ y _ => vanish h hd hK x y, ?_⟩
  change ∑ x ∈ shifts K, |a x| * (1 + ∑ y ∈ shifts K, |matrix d x y|) ≤ b * mass K d
  refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (row_mass d hx) (abs_nonneg _)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right h.bound (zero_le_one.trans (mass_ge _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert
end
