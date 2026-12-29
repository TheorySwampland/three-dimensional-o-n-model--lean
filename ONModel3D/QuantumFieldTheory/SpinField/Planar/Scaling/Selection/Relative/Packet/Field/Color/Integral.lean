module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Color
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single color with maximal sum controls the whole moment.
The diagonal contributions use the original one-point moment, and
all products are between sites at the prescribed separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Color

open Finset MeasureTheory
open scoped Classical

variable {I Ω : Type} [Fintype I] {p r : ℕ} {B C D : ℝ}

def far (r : ℕ) (u : I → Site) (i : I) : Finset I :=
  univ.filter fun j => (r:ℝ) ≤ ‖u i - u j‖

private theorem pointwise (u : I → Site) (hu : Function.Injective u)
    (hr : 0 < r) (hp : 0 < p) (hD : (Fintype.card I:ℝ) ≤ D)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i)^p ≤ ((r^3:ℕ):ℝ)^p * ((2:ℝ)^p * ∑ i, (x i)^p +
      D^(2*p) * ∑ i, ∑ j ∈ far r u i, Real.sqrt ((x i)^p) * Real.sqrt ((x j)^p)) := by
  let F (c : Color r) := ∑ i ∈ fiber hr u univ c, x i
  have hn : (univ : Finset (Color r)).Nonempty := ⟨fun _ => ⟨0,hr⟩,mem_univ _⟩
  obtain ⟨c,_,hc⟩ := exists_max_image univ F hn
  let s := fiber hr u univ c
  have hs : ∑ i, x i ≤ ((r^3:ℕ):ℝ) * ∑ i ∈ s, x i := by
    rw [← sum hr u univ x,← card,← card_univ,← nsmul_eq_mul]
    exact sum_le_card_nsmul _ F _ hc
  have hD₀ : 0 ≤ D := (Nat.cast_nonneg _).trans hD
  have hcard : (s.card:ℝ) ≤ D := (Nat.cast_le.mpr (card_le_univ _)).trans hD
  refine (pow_le_pow_left₀ (sum_nonneg fun i _ => hx i) hs p).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ((moment_root_sum s hp (fun i _ => hx i) hcard).trans ?_)
    (by positivity)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ => pow_nonneg (hx i) _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (sum_le_sum (s := s) (g := fun i => ∑ j ∈ far r u i,
    Real.sqrt ((x i)^p) * Real.sqrt ((x j)^p)) fun i hi => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        sum_nonneg fun _ _ => by positivity)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,separated hu hi (mem_of_mem_erase hj)
    (mem_erase.mp hj).1.symm⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} {x : I → Ω → ℝ}

private theorem pair_integrable {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω) :
    Integrable (fun ω => Real.sqrt (f ω) * Real.sqrt (g ω)) μ := by
  refine (hf.add hg).mono'
    (hf.aemeasurable.sqrt.mul hg.aemeasurable.sqrt).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity),Pi.add_apply]
  nlinarith only [Real.sq_sqrt (hf₀ ω),Real.sq_sqrt (hg₀ ω),
    sq_nonneg (Real.sqrt (f ω) - Real.sqrt (g ω)),hf₀ ω,hg₀ ω]

private theorem count (s : Finset I) (hD : (Fintype.card I:ℝ) ≤ D)
    {f : I → ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, f i ≤ B) : ∑ i ∈ s, f i ≤ D*B := by
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_univ _)).trans hD) hB

theorem integral (u : I → Site) (hu : Function.Injective u) (hr : 0 < r) (hp : 0 < p)
    (hD : (Fintype.card I:ℝ) ≤ D) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : ∀ i, Integrable (fun ω => x i ω ^ p) μ) (hx₀ : ∀ i ω, 0 ≤ x i ω)
    (hdiag : ∀ i, (∫ ω, x i ω ^ p ∂μ) ≤ B)
    (hpair : ∀ i j, (r:ℝ) ≤ ‖u i - u j‖ →
      (∫ ω, Real.sqrt (x i ω^p) * Real.sqrt (x j ω^p) ∂μ) ≤ C) :
    (∫ ω, (∑ i, x i ω)^p ∂μ) ≤
      ((r^3:ℕ):ℝ)^p * ((2:ℝ)^p * D * B + D^(2*p) * D^2 * C) := by
  let z (i j : I) (ω : Ω) := Real.sqrt (x i ω^p) * Real.sqrt (x j ω^p)
  let y (i : I) (ω : Ω) := ∑ j ∈ far r u i, z i j ω
  have hz (i j) : Integrable (z i j) μ :=
    pair_integrable (hx i) (hx j) (fun ω => pow_nonneg (hx₀ i ω) _)
      (fun ω => pow_nonneg (hx₀ j ω) _)
  have hy (i) : Integrable (y i) μ := integrable_finsetSum _ fun j _ => hz i j
  have hf := integrable_finsetSum univ fun i _ => hx i
  have hg := integrable_finsetSum univ fun i _ => hy i
  refine (integral_mono_of_nonneg
    (.of_forall fun ω => pow_nonneg (sum_nonneg fun i _ => hx₀ i ω) p)
    (((hf.const_mul ((2:ℝ)^p)).add (hg.const_mul (D^(2*p)))).const_mul (((r^3:ℕ):ℝ)^p))
    (.of_forall fun ω => pointwise u hu hr hp hD (fun i => hx₀ i ω))).trans ?_
  rw [integral_const_mul,integral_add' (hf.const_mul _) (hg.const_mul _),integral_const_mul,
    integral_const_mul,integral_finsetSum _ (fun i _ => hx i),integral_finsetSum _ (fun i _ => hy i)]
  have hD₀ : 0 ≤ D := (Nat.cast_nonneg _).trans hD
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (count univ hD hB fun i _ => hdiag i) (by positivity)
  rw [mul_assoc,sq,mul_assoc D]
  refine mul_le_mul_of_nonneg_left (count univ hD (mul_nonneg hD₀ hC) ?_) (by positivity)
  intro i _
  unfold y
  rw [integral_finsetSum _ fun j _ => hz i j]
  exact count _ hD hC fun j hj => hpair i j (mem_filter.mp hj).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Color
end
