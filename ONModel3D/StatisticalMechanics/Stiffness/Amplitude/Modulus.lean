module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Wave
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The symbol times the squared momentum has one modulus of continuity at every
small scale, measured by the relative Euclidean displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open scoped Topology

/-- The Euclidean length of a momentum given in product coordinates. -/
def size (k : Momentum) : ℝ := ‖(WithLp.toLp 2 k : Space)‖

theorem size_nonneg (k : Momentum) : 0 ≤ size k := norm_nonneg _

theorem size_sq (k : Momentum) : size k ^ 2 = momentumSq k := by
  simpa [size, momentumSq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 k : Space)

theorem size_pos {k : Momentum} (hk : k ≠ 0) : 0 < size k :=
  norm_pos_iff.mpr fun h => hk ((WithLp.toLp_eq_zero 2).mp h)

theorem abs_le_size (k : Momentum) (i : Fin 3) : |k i| ≤ size k :=
  PiLp.norm_apply_le (WithLp.toLp 2 k : Space) i

theorem size_le_add (k l : Momentum) : size l ≤ size k + size (l - k) :=
  norm_le_norm_add_norm_sub' (WithLp.toLp 2 l : Space) (WithLp.toLp 2 k)

theorem abs_size_sub_le (k l : Momentum) : |size l - size k| ≤ size (l - k) :=
  abs_norm_sub_norm_le (WithLp.toLp 2 l : Space) (WithLp.toLp 2 k)

variable {F : Momentum → ℂ}

theorem exists_modulus (h : IsScaleRegular 1 F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k l : Momentum, k ≠ 0 → (∀ i, |k i| ≤ 1) → (∀ i, |l i| ≤ 1) →
      size (l - k) ≤ δ * size k →
        ‖(momentumSq l * F l : ℂ) - momentumSq k * F k‖ ≤ ε := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨η, hη, hm⟩ := h.modulus (ε/2) (by positivity)
  let D := 6 * (|C| + ε)
  have hD : 0 < D := by positivity
  let δ := min (min 1 (Real.sqrt η)) (ε / D)
  have hδ : 0 < δ := lt_min (lt_min one_pos (Real.sqrt_pos.mpr hη)) (by positivity)
  refine ⟨δ, hδ, fun k l hk hk1 hl1 hkl => ?_⟩
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδη : δ ^ 2 ≤ η := by
    have hs : δ ≤ Real.sqrt η := (min_le_left _ _).trans (min_le_right _ _)
    exact (pow_le_pow_left₀ hδ.le hs 2).trans_eq (Real.sq_sqrt hη.le)
  have hδD : δ * D ≤ ε := (le_div_iff₀ hD).mp (min_le_right _ _)
  have hp := size_pos hk
  have hz : k ∈ zone := by
    have hπ := Real.two_le_pi
    constructor <;> intro i <;> have := abs_le.mp (hk1 i) <;> dsimp <;> linarith
  have hb := hC k hz hk
  have hd : momentumSq (l - k) ≤ η * momentumSq k := by
    rw [← size_sq, ← size_sq]
    calc
      _ ≤ (δ * size k) ^ 2 := pow_le_pow_left₀ (size_nonneg _) hkl 2
      _ = δ ^ 2 * size k ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hδη (sq_nonneg _)
  have hv := hm k l hk hk1 hl1 hd
  rw [pow_one, ← size_sq] at hb hv
  have hF : size k ^ 2 * ‖F l‖ ≤ |C| + ε := by
    have hn : ‖F l‖ ≤ ‖F k‖ + ‖F l - F k‖ := norm_le_norm_add_norm_sub' _ _
    have := mul_le_mul_of_nonneg_left hn (sq_nonneg (size k))
    have := le_abs_self C
    nlinarith
  have hq : |size l ^ 2 - size k ^ 2| ≤ 3 * δ * size k ^ 2 := by
    have h₁ := (abs_size_sub_le k l).trans hkl
    have h₂ : size l + size k ≤ 3 * size k := by
      have := size_le_add k l
      nlinarith
    have hn := add_nonneg (size_nonneg l) (size_nonneg k)
    rw [sq_sub_sq, abs_mul, abs_of_nonneg hn]
    calc
      _ ≤ (3 * size k) * (δ * size k) := mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have he : (momentumSq l * F l : ℂ) - momentumSq k * F k =
      ((size l ^ 2 - size k ^ 2 : ℝ) : ℂ) * F l + ((size k ^ 2 : ℝ) : ℂ) * (F l - F k) := by
    rw [← size_sq, ← size_sq]
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (sq_nonneg (size k))]
  have h₁ : |size l ^ 2 - size k ^ 2| * ‖F l‖ ≤ 3 * δ * (|C| + ε) :=
    calc
      _ ≤ 3 * δ * size k ^ 2 * ‖F l‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = 3 * δ * (size k ^ 2 * ‖F l‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)
  have h₂ : δ * D = 2 * (3 * δ * (|C| + ε)) := by simp only [D]; ring
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
