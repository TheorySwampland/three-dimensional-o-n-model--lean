module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Level
import Mathlib.Tactic.Positivity

/-! Pass from estimates on one graph at a time to the full common
depth and actual depth estimates on the weighted table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

open Asymptotics Real Filter Finset

variable {Ω ι T R : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {X : Space Ω T R}
    {l : Filter ι} {a A : ι → ℝ} {n : ι → ℕ} {f : ι → ℕ → T} {C H ε : ℝ}

/-- A coarse bound pays the complexity of this graph once. Its
threshold C and the exponent H will work at every degree. -/
def Rough (l : Filter ι) (X : Space Ω T R) (A : ι → ℝ) (n : ι → ℕ)
    (f : ι → ℕ → T) (C H : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, X.size x ≤ A s →
    ∀ j ∈ Icc (start C (X.size x)) (n s),
      ‖X.read x (f s j)‖ ≤ K * exp (H * X.size x + ε * j)

theorem Rough.common_bound (h : Rough l X A n f C H) (hr : Room l a A n)
    (hH : 0 ≤ H) (hε : 0 < ε) {B D : ℕ}
    (hJ : ∀ᶠ s in l, ∀ t ≤ B * window a s, start C t ≤ depth a D s) :
    common X a f B D =O[l]
      fun s => exp (H * B * window a s + ε * depth a D s) := by
  obtain ⟨K,hK,hf⟩ := h ε hε
  apply IsBigO.of_bound K
  filter_upwards [hf, hr.graphs B, hr.interior D, hJ] with s hs hg hd hj
  rw [Real.norm_of_nonneg (exp_pos _).le]
  refine X.mask_bound (by positivity) fun x hx => ?_
  refine (hs x (hx.trans hg) _ (mem_Icc.mpr ⟨hj _ hx, hd⟩)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hK
  rw [Real.exp_le_exp, mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hx hH) _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {raw : ι → FormalMultilinearSeries ℝ E T} {Z : ι → T}
    {F : ι → ℕ → FormalMultilinearSeries ℝ E T}

/-- The same uncut family supplies the moving table at every graph
cutoff and common depth. -/
def Space.layer (X : Space Ω T R) (a : ι → ℝ)
    (F : ι → ℕ → FormalMultilinearSeries ℝ E T) (B D : ℕ) (s : ι) :=
  (X.cut a B s).compFormalMultilinearSeries (F s (depth a D s))

/-- Uniform thresholds enter only the coarse bound. All graphwise
refinement and decay constants may be chosen degree by degree. -/
structure Data (l : Filter ι) (X : Space Ω T R) (A : ι → ℝ) (n : ι → ℕ)
    (raw : ι → FormalMultilinearSeries ℝ E T) (Z : ι → T)
    (F : ι → ℕ → FormalMultilinearSeries ℝ E T) : Prop where
  stationary : Decay l X Z
  level : ∀ i, Level l (X.degree E i) A n (fun s => raw s i) (fun s j => F s j i)
  rough : ∃ C ≥ (1:ℝ), ∃ H ≥ (0:ℝ), ∀ i,
    Rough l (X.degree E i) A n (fun s j => F s j i) C H

theorem Data.estimate (h : Data l X A n raw Z F) (ha : PositiveScale l a)
    (hr : Room l a A n) : Estimate l a raw Z (X.cut a) (X.layer a F) where
  bounded := bounded_coeff (fun i => (h.level i).decay hr)
  continuous := X.continuous l a
  stationary := h.stationary.reserve a
  exterior := exterior_coeff (fun i => (h.level i).decay hr) a
  growth B := by
    obtain ⟨C,hC,H,hH,hf⟩ := h.rough
    refine ⟨H * B, ?_⟩
    filter_upwards [valid hC ha B] with D hd
    intro i ε hε
    exact (hf i).common_bound hr hH hε hd
  adjacent B i := (h.level i).adjacent hr ha B

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
