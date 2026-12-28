module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region

/-!
# Uniform variance of smeared fields

The weights of a smeared spin field on a fine lattice are at most a
constant times the volume of a cell times the unit of the field. Their
variance is bounded uniformly in the spacing and in the finite region.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter Set StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge (freeGraph response response_nonneg response_le_twoPoint)
open NonGaussian.Bridge.Chain (variance spread)
open NonGaussian.Threshold (betaChi_pos)
open Critical Critical.Interaction Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

/-- The weight of one cell in the unit of the field. -/
def mesh (z : Spacing → Spacing) (a : Spacing) : ℝ := a.val ^ 3 * (z a).val

theorem mesh_pos (z : Spacing → Spacing) (a : Spacing) : 0 < mesh z a :=
  mul_pos (pow_pos a.property 3) (z a).property

/-- Weights of size one cell on a bounded window. -/
structure Loaded (z : Spacing → Spacing) (a : Spacing) (B R : ℝ) (w : Site → ℝ) : Prop where
  bound : ∀ x, |w x| ≤ B * mesh z a
  support : ∀ x, w x ≠ 0 → a.val * ‖x‖ ≤ R

/-- The quadratic form of the free state on any set of sites. -/
theorem form_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {B : ℝ} (hB : 0 < B) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot, ∀ (Y : Finset Site) (w : Site → ℝ),
      Loaded z a B R w → spinForm ν Y (fun x => |w x|) ≤ C := by
  obtain ⟨L, hL, hl⟩ := Stress.Fixed.Construction.SmallWindow.spinForm_bound hν hS h (d := 1)
    (by linarith [h.upper]) (by norm_num) R
  refine ⟨B ^ 2 * L, by positivity, ?_⟩
  filter_upwards [hl, eventually_le_atBot (⟨1, one_pos⟩ : Spacing)] with a ha ha' Y w hw
  have hm := mesh_pos z a
  let g (x : Site) : ℝ := w x / (B * mesh z a)
  have hg (x : Site) : |g x| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos hB hm)]
    exact (div_le_one (mul_pos hB hm)).mpr (hw.bound x)
  let Z := Y.filter fun x => w x ≠ 0
  have hz := ha 1 0 Z g ha' le_rfl (fun y _ => hg y) fun y hy => by
    rw [sub_zero, mul_one]
    exact hw.support y (Finset.mem_filter.mp hy).2
  rw [Real.one_rpow, one_pow, mul_one] at hz
  have he (x : Site) : |w x| = B * |a.val ^ 3 * (z a).val * g x| := by
    change _ = B * |mesh z a * (w x / (B * mesh z a))|
    rw [← abs_of_pos hB, ← abs_mul, abs_of_pos hB]
    congr 1
    field_simp
  have hf : spinForm ν Y (fun x => |w x|) = spinForm ν Z fun x => |w x| := by
    have hs (F : Site → ℝ) (hF : ∀ x, w x = 0 → F x = 0) : ∑ x ∈ Y, F x = ∑ x ∈ Z, F x :=
      (Finset.sum_filter_of_ne (p := fun x => w x ≠ 0) fun x _ hx hw₀ => hx (hF x hw₀)).symm
    rw [spinForm, spinForm, hs _ fun x hx => by simp [hx]]
    exact Finset.sum_congr rfl fun x _ => hs _ fun y hy => by simp [hy]
  have hq : spinForm ν Z (fun x => |w x|) =
      B ^ 2 * spinForm ν Z fun x => |a.val ^ 3 * (z a).val * g x| := by
    simp only [spinForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [he x, he y]
    ring
  rw [hf, hq]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

/-- The variance in a finite free region is bounded by the quadratic form. -/
theorem variance_form (hν : IsFreeBoundaryState betaChi ν) (Λ : Finset Site) (w : Site → ℝ) :
    variance (freeGraph betaChi_pos.le Λ) (fun x : ↥Λ => |w x.val|) 1 ≤
      spinForm ν Λ fun x => |w x| := by
  rw [spinForm, ← Finset.sum_coe_sort Λ]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [spread, Finset.mul_sum, ← Finset.sum_coe_sort Λ]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (response_le_twoPoint hν le_rfl x y) (by positivity)

section General

variable {I E : Type} [Fintype I] [Fintype E]
  (g : NonGaussian.Bridge.Graph I E)

/-- The responses between two fields are bounded by the variance of their sum. -/
theorem response_sum (h k : I → Fin 2 → ℝ) :
    (∑ a, ∑ b, size h a * size k b * response g 1 a b) ≤ variance g (size h + size k) 1 := by
  refine Finset.sum_le_sum fun a _ => ?_
  rw [spread, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (le_add_of_nonneg_right (size_nonneg k a)) (le_add_of_nonneg_left (size_nonneg h b))
    (size_nonneg k b) (add_nonneg (size_nonneg h a) (size_nonneg k a))) (response_nonneg ..)

end General

/-- Uniform variance for two loaded fields in every finite region. -/
theorem variance_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {B : ℝ} (hB : 0 < B) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot, ∀ (Λ : Finset Site) (p q : Site → Fin 2 → ℝ),
      (∀ c, Loaded z a B R fun x => p x c) → (∀ c, Loaded z a B R fun x => q x c) →
      variance (freeGraph betaChi_pos.le Λ)
        (size (fun x : ↥Λ => p x.val) + size fun x : ↥Λ => q x.val) 1 ≤ C := by
  obtain ⟨C, hC, hc⟩ := form_bound hν hS h (B := 4 * B) (by positivity) R
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with a ha Λ p q hp hq
  let w (x : Site) : ℝ := (∑ c, |p x c|) + ∑ c, |q x c|
  have hw₀ (x : Site) : 0 ≤ w x := by positivity
  have hw : Loaded z a (4 * B) R w := by
    constructor
    · intro x
      rw [abs_of_nonneg (hw₀ x)]
      have h₁ := (hp 0).bound x
      have h₂ := (hp 1).bound x
      have h₃ := (hq 0).bound x
      have h₄ := (hq 1).bound x
      simp only [w, Fin.sum_univ_two]
      linarith
    · intro x hx
      by_contra hn
      have h₁ (c : Fin 2) : p x c = 0 := by_contra fun h₀ => hn ((hp c).support x h₀)
      have h₂ (c : Fin 2) : q x c = 0 := by_contra fun h₀ => hn ((hq c).support x h₀)
      exact hx (by simp [w, h₁, h₂])
  have he : (size (fun x : ↥Λ => p x.val) + size fun x : ↥Λ => q x.val) =
      fun x : ↥Λ => |w x.val| := by
    funext x
    exact (abs_of_nonneg (hw₀ x.val)).symm
  rw [he]
  exact (variance_form hν Λ w).trans (ha Λ w hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
