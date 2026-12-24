module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Exhaust
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Moment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The marked kernel of the infinite volume. The box kernels increase with the
box for every environment, so their supremum is their limit. It is symmetric, at
most the product of the amplitudes, and it decreases in the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory Function
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open FixedCenter.Large.Wick (path path_nonneg)
open Mark (mass mass_pos signMean signSum pin fieldSource)
open scoped Topology

variable {β s s' : ℝ} {Λ Ω : Finset Site} {a ξ : Site → ℝ} {x y : Site}

theorem boxKernel_nonneg (hβ : 0 ≤ β) (s : ℝ) (Λ : Finset Site) (ξ : Site → ℝ) (x y : Site) :
    0 ≤ boxKernel β s Λ ξ x y := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · rw [boxKernel_in β s ξ h.1 h.2]
    exact Mark.kernel_nonneg (inner_nonneg hβ) _ _ _
  · exact (boxKernel_out β s ξ h).symm.le

theorem boxKernel_symm (β s : ℝ) (Λ : Finset Site) (ξ : Site → ℝ) (x y : Site) :
    boxKernel β s Λ ξ x y = boxKernel β s Λ ξ y x := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · rw [boxKernel_in β s ξ h.1 h.2, boxKernel_in β s ξ h.2 h.1]
    exact Mark.kernel_symm (inner_symm β Λ) _ _ _
  · rw [boxKernel_out β s ξ h, boxKernel_out β s ξ fun h' => h h'.symm]

/-- Arbitrary exterior signs and a smaller field increase the kernel of a box. -/
theorem boxKernel_le_tinted (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (hs : |s| ≤ s') (Λ : Finset Site)
    (ω : Site → Bool) (x y : Site) :
    boxKernel β s' Λ a x y ≤ boxKernel β s Λ (tinted ω a) x y := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · rw [boxKernel_in β s' a h.1 h.2, boxKernel_signed β s Λ a ω h.1 h.2]
    refine kernel_anti (inner_symm β Λ) (inner_nonneg hβ)
      (abs_outer_le hβ hs fun x => ?_) (fun i => ha i) _ _
    rw [tinted, abs_mul, Frozen.sign_abs, one_mul, abs_of_nonneg (ha x)]
  · rw [boxKernel_out β s' a h, boxKernel_out β s _ h]

theorem boxKernel_anti (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (hs : 0 ≤ s) (h : s ≤ s')
    (Λ : Finset Site) (x y : Site) : boxKernel β s' Λ a x y ≤ boxKernel β s Λ a x y := by
  have := boxKernel_le_tinted hβ ha ((abs_of_nonneg hs).trans_le h) Λ (fun _ => true) x y
  rwa [tinted_true] at this

theorem plusBox_mono_of_le (β s : ℝ) (a : Site → ℝ) (Λ : Finset Site)
    {F G : (Site → Bool) → ℝ} (h : ∀ ω, F ω ≤ G ω) : plusBox β s a Λ F ≤ plusBox β s a Λ G :=
  Frozen.average_mono (fun b => (Frozen.chance_pos _ _ _ _ b).le) fun _ => h _

theorem plusBox_const (β s : ℝ) (a : Site → ℝ) (Λ : Finset Site) (c : ℝ) :
    plusBox β s a Λ (fun _ => c) = c := Frozen.average_const (Frozen.sum_chance _ _ _ _) c

/-- The box kernels increase with the box, for every environment. -/
theorem boxKernel_mono (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    Monotone fun Λ => boxKernel β s Λ a x y := by
  intro Λ Ω h
  change boxKernel β s Λ a x y ≤ boxKernel β s Ω a x y
  by_cases hm : x ∈ Λ ∧ y ∈ Λ
  · refine le_trans ?_ (plusBox_boxKernel_le hβ ha s h hm.1 hm.2)
    rw [← plusBox_const β s a Ω (boxKernel β s Λ a x y)]
    exact plusBox_mono_of_le β s a Ω fun ω =>
      boxKernel_le_tinted hβ ha (abs_of_nonneg hs).le Λ ω x y
  · exact (boxKernel_out β s a hm).trans_le (boxKernel_nonneg hβ s Ω a x y)

theorem boxKernel_le_pair (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hx : x ∈ Λ)
    (hy : y ∈ Λ) : boxKernel β s Λ a x y ≤
      a x * a y * plusBox β s a Λ fun ω => sign (ω x) * sign (ω y) := by
  rw [boxKernel_in β s a hx hy, plusBox_pair hx hy]
  refine (Mark.kernel_le (inner_symm β Λ) (inner_nonneg hβ) (outer_nonneg hβ hs ha) _ _ _).trans_eq ?_
  refine congrArg (a x * a y * ·) (congrArg (signMean _ _ · _) (funext fun u => ?_))
  rw [word_add, word_single, word_single]

theorem plusBox_abs_le {F : (Site → Bool) → ℝ} {B : ℝ} (hF : ∀ ω, |F ω| ≤ B) :
    |plusBox β s a Λ F| ≤ B :=
  abs_le.mpr ⟨(plusBox_const β s a Λ (-B)).symm.trans_le
      (plusBox_mono_of_le β s a Λ fun ω => (abs_le.mp (hF ω)).1),
    (plusBox_mono_of_le β s a Λ fun ω => (abs_le.mp (hF ω)).2).trans_eq (plusBox_const β s a Λ B)⟩

theorem boxKernel_le_mul (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (Λ : Finset Site)
    (x y : Site) : boxKernel β s Λ a x y ≤ a x * a y := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · refine (boxKernel_le_pair hβ hs ha h.1 h.2).trans
      (mul_le_of_le_one_right (mul_nonneg (ha x) (ha y)) ?_)
    exact (le_abs_self _).trans (plusBox_abs_le fun ω => by
      rw [abs_mul, Frozen.sign_abs, Frozen.sign_abs, one_mul])
  · rw [boxKernel_out β s a h]
    exact mul_nonneg (ha x) (ha y)

theorem bddAbove_boxKernel (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    BddAbove (Set.range fun Λ => boxKernel β s Λ a x y) :=
  ⟨a x * a y, by rintro _ ⟨Λ, rfl⟩; exact boxKernel_le_mul hβ hs ha Λ x y⟩

theorem boxKernel_le_kernel (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (Λ : Finset Site)
    (x y : Site) : boxKernel β s Λ a x y ≤ kernel β s a x y :=
  le_ciSup (bddAbove_boxKernel hβ hs ha x y) Λ

/-- The marked kernel is the limit along all finite boxes. -/
theorem tendsto_boxKernel (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    Tendsto (fun Λ => boxKernel β s Λ a x y) atTop (𝓝 (kernel β s a x y)) :=
  tendsto_atTop_ciSup (boxKernel_mono hβ hs ha x y) (bddAbove_boxKernel hβ hs ha x y)

theorem kernel_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    0 ≤ kernel β s a x y := (boxKernel_nonneg hβ s ∅ a x y).trans (boxKernel_le_kernel hβ hs ha ∅ x y)

theorem kernel_symm (β s : ℝ) (a : Site → ℝ) (x y : Site) : kernel β s a x y = kernel β s a y x :=
  iSup_congr fun Λ => boxKernel_symm β s Λ a x y

theorem kernel_le_mul (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    kernel β s a x y ≤ a x * a y := ciSup_le fun Λ => boxKernel_le_mul hβ hs ha Λ x y

/-- The kernel decreases in the field. -/
theorem kernel_anti_field (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (hs : 0 ≤ s) (h : s ≤ s') (x y : Site) :
    kernel β s' a x y ≤ kernel β s a x y :=
  ciSup_le fun Λ => (boxKernel_anti hβ ha hs h Λ x y).trans (boxKernel_le_kernel hβ hs ha Λ x y)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
