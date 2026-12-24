module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Path
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Griffiths
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The marked kernel decreases when the field is replaced by a larger
nonnegative field. A larger field gives a larger force on every amplitude, so
the weight of each completed path becomes smaller. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Function
open FixedCenter.Large.Wick (path path_nonneg signed)
open Mark (mass signSum signMean pin mass_pos contDiff_mass continuous_mass continuous_pin
  pin_nonneg)

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {ℓ ℓ' a : V → ℝ}

/-- The derivative of the logarithm of the partition function in one amplitude. -/
def strain (J : V → V → ℝ) (ℓ a : V → ℝ) (i : V) : ℝ :=
  ℓ i * signMean J ℓ (word (Pi.single i 1)) a +
    ∑ j, J i j * (a j * signMean J ℓ (word (Pi.single i 1 + Pi.single j 1)) a)

theorem hasDerivAt_mass (hJ : ∀ x y, J x y = J y x) (ℓ a : V → ℝ) (i : V) :
    HasDerivAt (fun t => mass J ℓ (update a i t)) (mass J ℓ a * strain J ℓ a i) (a i) := by
  refine (Mark.hasDerivAt_signSum hJ (fun _ => 1) i a).congr_deriv ?_
  have h1 (s : V → ℤˣ) : 1 * (((s i : ℤ) : ℝ) * (ℓ i + ∑ j, J i j * (a j * ((s j : ℤ) : ℝ)))) =
      ℓ i * word (Pi.single i 1) s +
        ∑ j, J i j * a j * word (Pi.single i 1 + Pi.single j 1) s := by
    simp only [word_add, word_single, one_mul, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun j _ => by ring)
  simp only [h1]
  rw [Mark.signSum_add, Mark.signSum_const_mul, Mark.signSum_sum]
  simp only [Mark.signSum_const_mul, strain, signMean]
  have hz := (mass_pos (J := J) (ℓ := ℓ) a).ne'
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by field_simp) (Finset.sum_congr rfl fun j _ => by field_simp)

theorem strain_mono (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, |ℓ i| ≤ ℓ' i) (ha : ∀ i, 0 ≤ a i)
    (i : V) : strain J ℓ a i ≤ strain J ℓ' a i := by
  have h0 (p : V → ℕ) : |signMean J ℓ (word p) a| ≤ signMean J ℓ' (word p) a :=
    abs_word_le (fun i j => (abs_of_nonneg (hJ i j)).le) hℓ (fun i => (abs_of_nonneg (ha i)).le) p
  refine add_le_add ?_ (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h0 _)) (ha j)) (hJ i j))
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hℓ i) (h0 _) (abs_nonneg _) ((abs_nonneg _).trans (hℓ i))

/-- The ratio of two partition functions grows with every amplitude. -/
theorem ratio_mono (hs : ∀ x y, J x y = J y x) (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, |ℓ i| ≤ ℓ' i)
    (ha : ∀ i, 0 ≤ a i) (i : V) {t : ℝ} (ht : t ∈ Set.Icc 0 (a i)) :
    mass J ℓ' (update a i t) / mass J ℓ (update a i t) ≤ mass J ℓ' a / mass J ℓ a := by
  let f (t : ℝ) := mass J ℓ' (update a i t) / mass J ℓ (update a i t)
  have hd (t : ℝ) : HasDerivAt f (f t * (strain J ℓ' (update a i t) i -
      strain J ℓ (update a i t) i)) t := by
    have h1 := hasDerivAt_mass hs ℓ' (update a i t) i
    have h2 := hasDerivAt_mass hs ℓ (update a i t) i
    simp only [update_idem, update_self] at h1 h2
    have hz := (mass_pos (J := J) (ℓ := ℓ) (update a i t)).ne'
    refine (h1.div h2 hz).congr_deriv ?_
    simp only [f]
    field_simp
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact mul_nonneg (div_nonneg (mass_pos _).le (mass_pos _).le)
      (sub_nonneg.mpr (strain_mono hJ hℓ (update_nonneg' ha (le_of_lt ht)) i))
  have h := hm (Set.mem_Ici.mpr ht.1) (Set.mem_Ici.mpr (ha i)) ht.2
  simpa only [f, update_eq_self] using h

/-- A larger nonnegative field gives a smaller marked kernel. -/
theorem kernel_anti (hs : ∀ x y, J x y = J y x) (hJ : ∀ i j, 0 ≤ J i j)
    (hℓ : ∀ i, |ℓ i| ≤ ℓ' i) (ha : ∀ i, 0 ≤ a i) (i j : V) :
    Mark.kernel J ℓ' a i j ≤ Mark.kernel J ℓ a i j := by
  have hz (ℓ : V → ℝ) (r : V → ℝ) := mass_pos (J := J) (ℓ := ℓ) r
  have h := path_le_mul (J := J) (J' := J) (g := pin (mass J ℓ) j) (g' := pin (mass J ℓ') j)
    (ρ := fun r => mass J ℓ' r / mass J ℓ r) hJ (fun _ _ => le_rfl)
    (continuous_pin continuous_mass j) (continuous_pin continuous_mass j) (pin_nonneg j)
    (fun r _ => div_nonneg (hz ℓ' r).le (hz ℓ r).le)
    (fun r hr i t ht => ratio_mono hs hJ hℓ hr i ht) (fun k r _ => by
      unfold pin
      split_ifs
      · exact (div_mul_cancel₀ _ (hz ℓ r).ne').symm.le
      · rw [mul_zero]) i ha
  rw [Mark.kernel_eq_path, Mark.kernel_eq_path, div_le_iff₀ (hz ℓ' a)]
  refine h.trans_eq ?_
  have := (hz ℓ a).ne'
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
