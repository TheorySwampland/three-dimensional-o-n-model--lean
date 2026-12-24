module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Free
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Free boundary conditions as vanishing exterior coordinates. The free kernel
dominates the kernels of all smaller boxes with positive exterior signs, and the
free mean signs are below those of the smaller boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory Function
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open FixedCenter.Large.Wick (energy signed)
open Mark (mass mass_pos signMean signSum reading)

variable {β s : ℝ} {Λ Ω : Finset Site} {a d : Site → ℝ} {x y : Site}

/-- The coordinates in a region, extended by zero. -/
def confine (Λ : Finset Site) (a : Site → ℝ) (x : Site) : ℝ := if x ∈ Λ then a x else 0

theorem confine_in (a : Site → ℝ) (hx : x ∈ Λ) : confine Λ a x = a x := ite_eq_left hx

theorem confine_nonneg (ha : ∀ x, 0 ≤ a x) (x : Site) : 0 ≤ confine Λ a x := by
  unfold confine
  split_ifs
  exacts [ha x, le_rfl]

theorem within_confine (Λ : Finset Site) (a : Site → ℝ) : within Λ (confine Λ a) = within Λ a :=
  funext fun i => confine_in a i.property

theorem outer_confine (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) :
    outer β s Λ (confine Λ a) = fun _ => s := by
  funext i
  refine (congrArg (s + ·) (Finset.sum_eq_zero fun y hy => ?_)).trans (add_zero s)
  rw [confine, ite_eq_right (Finset.mem_sdiff.mp hy).2, mul_zero]

theorem tinted_confine (Λ : Finset Site) (ω : Site → Bool) (a : Site → ℝ) :
    tinted ω (confine Λ a) = confine Λ (tinted ω a) := by
  funext x
  by_cases hx : x ∈ Λ <;> simp [tinted, confine, hx]

theorem boxKernel_confine (β s : ℝ) (a : Site → ℝ) (hx : x ∈ Λ) (hy : y ∈ Λ) :
    boxKernel β s Λ (confine Λ a) x y =
      Mark.kernel (inner β Λ) (fun _ => s) (within Λ a) ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [boxKernel_in β s _ hx hy, outer_confine, within_confine]

/-- The free kernel dominates the kernels of the smaller boxes. -/
theorem boxKernel_le_confine (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (h : Λ ⊆ Ω)
    (x y : Site) : boxKernel β s Λ a x y ≤ boxKernel β s Ω (confine Ω a) x y := by
  refine (boxKernel_mono hβ hs ha x y h).trans ?_
  change boxKernel β s Ω a x y ≤ _
  by_cases hm : x ∈ Ω ∧ y ∈ Ω
  · rw [boxKernel_confine β s a hm.1 hm.2, boxKernel_in β s a hm.1 hm.2]
    refine kernel_anti (inner_symm β Ω) (inner_nonneg hβ) (fun i => ?_) (fun i => ha i) _ _
    rw [abs_of_nonneg hs]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => mul_nonneg hβ (ha y))
  · rw [boxKernel_out β s a hm, boxKernel_out β s _ hm]

/-- The free mean signs are below the mean signs of the smaller boxes. -/
theorem plusBox_confine_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (h : Λ ⊆ Ω)
    (hx : x ∈ Λ) : plusBox β s (confine Ω a) Ω (fun ω => sign (ω x)) ≤
      plusBox β s a Λ fun ω => sign (ω x) := by
  refine le_trans ?_ (Frozen.plus_antitone (Frozen.bond_nonneg hβ ha) (Frozen.site s a)
    (fun _ _ h => Frozen.sign_mono (h x)) h)
  change _ ≤ plusBox β s a Ω _
  rw [plusBox_sign (h hx), plusBox_sign (h hx), within_confine, outer_confine]
  refine (le_abs_self _).trans (abs_word_le (abs_inner_le hβ) (fun i => ?_)
    (fun i => (abs_of_nonneg (ha i)).le) _)
  rw [abs_of_nonneg hs]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => mul_nonneg hβ (ha y))

/-- The free marked mean through the free kernel. -/
theorem mul_freeReading (β s : ℝ) (Λ : Finset Site) (d a : Site → ℝ) (i : ↥Λ) :
    a i * freeReading β s Λ d a i = ∑ y ∈ Λ, boxKernel β s Λ (confine Λ a) i y * d y := by
  rw [freeReading, ← Finset.sum_coe_sort Λ]
  refine (Mark.sum_kernel (within Λ d) (within Λ a) i).symm.trans
    (Finset.sum_congr rfl fun j _ => ?_)
  rw [boxKernel_confine β s a i.property j.property]
  rfl

theorem freeReading_own (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) (i : ↥Λ) :
    freeReading β s Λ (fun _ => s) a i = plusBox β s (confine Λ a) Λ fun ω => sign (ω i) := by
  rw [plusBox_sign i.property, within_confine, outer_confine, freeReading]
  refine (Mark.reading_own (inner_symm β Λ) _ _).trans ?_
  exact congrArg (signMean _ _ · _) (funext fun u => (word_single i u).symm)

/-- The free marked means are bounded by the source. -/
theorem abs_freeReading_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (d : Site → ℝ) (i : ↥Λ) : |freeReading β s Λ d a i| ≤ ∑ y ∈ Λ, |d y| := by
  have hc (x : Site) : 0 ≤ confine Λ a x := confine_nonneg (fun x => (ha x).1) x
  rcases (ha i).1.eq_or_lt with h0 | h0
  · have : freeReading β s Λ d a i = 0 := by
      rw [freeReading, reading, Mark.marked_zero (show within Λ a i = 0 from h0.symm), zero_div]
    rw [this, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · refine le_of_mul_le_mul_left ?_ h0
    rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0, mul_freeReading, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
    rw [abs_mul, abs_of_nonneg (boxKernel_nonneg hβ s Λ _ _ _)]
    refine mul_le_mul_of_nonneg_right ((boxKernel_le_mul hβ hs hc Λ _ y).trans ?_) (abs_nonneg _)
    rw [confine_in a i.property, confine_in a hy]
    exact mul_le_of_le_one_right (ha i).1 (ha y).2

/-- The mean signs of a box are continuous in the field and the amplitudes. -/
theorem continuous_plusBox (β : ℝ) (hx : x ∈ Λ) :
    Continuous fun p : ℝ × (Site → ℝ) => plusBox β p.1 p.2 Λ fun ω => sign (ω x) := by
  have h : Continuous fun p : (↥Λ → ℝ) × (↥Λ → ℝ) =>
      signMean (inner β Λ) p.1 (word (Pi.single ⟨x, hx⟩ 1)) p.2 := by
    refine Continuous.div ?_ (continuous_mass_joint _) fun p => (mass_pos p.2).ne'
    unfold signSum energy signed
    fun_prop
  simp only [plusBox_sign hx]
  refine h.comp (f := fun p : ℝ × (Site → ℝ) => (outer β p.1 Λ p.2, within Λ p.2))
    (Continuous.prodMk ?_ ?_)
  · refine continuous_pi fun i => continuous_fst.add (continuous_finsetSum _ fun z _ => ?_)
    exact continuous_const.mul ((continuous_apply z).comp continuous_snd)
  · exact continuous_pi fun i => (continuous_apply i.val).comp continuous_snd

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
