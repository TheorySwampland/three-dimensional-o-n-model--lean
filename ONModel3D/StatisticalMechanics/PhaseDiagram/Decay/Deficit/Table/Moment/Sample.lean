module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Bounded
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Truncation
public import Mathlib.Analysis.MeanInequalitiesPow

/-! Two independent samples with a fixed law: the overlap splits into a cross
term, two one-sided terms and a constant, and a product expansion gives a sum of
squares, non-gaussianity/positive/polynomial.md (3), (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open MeasureTheory

variable {S α β : Type} [MeasurableSpace S] [Fintype α] [Fintype β]

/-- The mean of a vector. -/
def mean (ν : Measure S) (u : S → α → ℝ) (a : α) : ℝ := ∫ s, u s a ∂ν

/-- The centred vector. -/
def dev (ν : Measure S) (u : S → α → ℝ) (s : S) (a : α) : ℝ := u s a - mean ν u a

/-- The corrected overlap of two samples. -/
def overlap (u : S → α → ℝ) (h : S → ℝ) (z : S × S) : ℝ :=
  ∑ a, u z.1 a * u z.2 a + h z.1 + h z.2

/-- The overlap of the centred vectors. -/
def cross (ν : Measure S) (u : S → α → ℝ) (z : S × S) : ℝ := ∑ a, dev ν u z.1 a * dev ν u z.2 a

/-- The one-sided part of the overlap. -/
def side (ν : Measure S) (u : S → α → ℝ) (h : S → ℝ) (s : S) : ℝ :=
  ∑ a, mean ν u a * dev ν u s a + (h s - ∫ x, h x ∂ν)

/-- The mean overlap. -/
def center (ν : Measure S) (u : S → α → ℝ) (h : S → ℝ) : ℝ :=
  ∑ a, mean ν u a ^ 2 + 2 * ∫ x, h x ∂ν

/-- The scalar product of a second vector at two samples. -/
def pair (F : S → β → ℝ) (z : S × S) : ℝ := ∑ k, F z.1 k * F z.2 k

/-- One entry of the mean of `Z ⊗ ... ⊗ Z ⊗ F` with a scalar weight. -/
def entry (ν : Measure S) (u : S → α → ℝ) (F : S → β → ℝ) (g : S → ℝ) (c : ℕ) (v : Fin c → α)
    (k : β) : ℝ := ∫ s, (∏ i, dev ν u s (v i)) * F s k * g s ∂ν

/-- The square of the Hilbert--Schmidt norm of the mean tensor. -/
def tensor (ν : Measure S) (u : S → α → ℝ) (F : S → β → ℝ) (g : S → ℝ) (c : ℕ) : ℝ :=
  ∑ v : Fin c → α, ∑ k, entry ν u F g c v k ^ 2

omit [MeasurableSpace S] [Fintype α] [Fintype β] in
theorem overlap_split [MeasurableSpace S] [Fintype α] (ν : Measure S) (u : S → α → ℝ) (h : S → ℝ)
    (z : S × S) : overlap u h z = cross ν u z + side ν u h z.1 + side ν u h z.2 + center ν u h := by
  have : ∑ a, u z.1 a * u z.2 a = ∑ a, dev ν u z.1 a * dev ν u z.2 a +
      ∑ a, mean ν u a * dev ν u z.1 a + ∑ a, mean ν u a * dev ν u z.2 a + ∑ a, mean ν u a ^ 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by unfold dev; ring
  rw [overlap, cross, side, side, center, this]; ring

section Bounded

variable {ν : Measure S} {u : S → α → ℝ} {F : S → β → ℝ} {h g : S → ℝ}

omit [Fintype α] in
theorem dev_bounded (hu : ∀ a, Bounded fun s => u s a) (a : α) : Bounded fun s => dev ν u s a :=
  (hu a).sub (.const _)

theorem overlap_bounded (hu : ∀ a, Bounded fun s => u s a) (hh : Bounded h) :
    Bounded (overlap u h) :=
  ((Bounded.sum _ fun a => ((hu a).comp measurable_fst).mul ((hu a).comp measurable_snd)).add
    (hh.comp measurable_fst)).add (hh.comp measurable_snd)

theorem cross_bounded (hu : ∀ a, Bounded fun s => u s a) : Bounded (cross ν u) :=
  Bounded.sum _ fun a => ((dev_bounded hu a).comp measurable_fst).mul
    ((dev_bounded hu a).comp measurable_snd)

theorem side_bounded (hu : ∀ a, Bounded fun s => u s a) (hh : Bounded h) :
    Bounded (side ν u h) :=
  (Bounded.sum _ fun a => (dev_bounded hu a).const_mul _).add (hh.sub (.const _))

theorem pair_bounded (hF : ∀ k, Bounded fun s => F s k) : Bounded (pair F) :=
  Bounded.sum _ fun k => ((hF k).comp measurable_fst).mul ((hF k).comp measurable_snd)

omit [Fintype α] [Fintype β] in
theorem entry_bounded (hu : ∀ a, Bounded fun s => u s a) (hF : ∀ k, Bounded fun s => F s k)
    (hg : Bounded g) {c : ℕ} (v : Fin c → α) (k : β) :
    Bounded fun s => (∏ i, dev ν u s (v i)) * F s k * g s :=
  ((Bounded.prod _ fun i => dev_bounded hu (v i)).mul (hF k)).mul hg

end Bounded

omit [Fintype α] [Fintype β] in
theorem partialExp_bounded {f : S → ℝ} (hf : Bounded f) (M : ℕ) (t : ℝ) :
    Bounded fun s => partialExp M (t * f s) :=
  Bounded.sum _ fun b => ((hf.const_mul t).pow b).div_const _

theorem tensor_nonneg (ν : Measure S) (u : S → α → ℝ) (F : S → β → ℝ) (g : S → ℝ) (c : ℕ) :
    0 ≤ tensor ν u F g c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable (ν : Measure S) [IsProbabilityMeasure ν] {u : S → α → ℝ} {F : S → β → ℝ} {h g : S → ℝ}

/-- The mean of a power of the cross term is a sum of squares. -/
theorem integral_cross_pow (hu : ∀ a, Bounded fun s => u s a) (hF : ∀ k, Bounded fun s => F s k)
    (hg : Bounded g) (r : ℕ) :
    ∫ z, pair F z * cross ν u z ^ r * (g z.1 * g z.2) ∂ν.prod ν = tensor ν u F g r := by
  have e (z : S × S) : pair F z * cross ν u z ^ r * (g z.1 * g z.2) =
      ∑ v : Fin r → α, ∑ k, ((∏ i, dev ν u z.1 (v i)) * F z.1 k * g z.1) *
        ((∏ i, dev ν u z.2 (v i)) * F z.2 k * g z.2) := by
    rw [pair, cross, Fintype.sum_pow, sum_mul_sum, sum_comm, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [prod_mul_distrib]; ring
  have b (v : Fin r → α) (k : β) := entry_bounded (ν := ν) hu hF hg v k
  have b2 (v : Fin r → α) (k : β) :=
    ((b v k).comp (measurable_fst (β := S))).mul ((b v k).comp (measurable_snd (α := S)))
  simp_rw [e]
  rw [integral_finsetSum _ fun v _ => (Bounded.sum _ fun k => b2 v k).integrable _]
  refine sum_congr rfl fun v _ => ?_
  rw [integral_finsetSum _ fun k _ => (b2 v k).integrable _]
  refine sum_congr rfl fun k _ => ?_
  rw [sq]
  exact integral_pair_mul (fun s => (∏ i, dev ν u s (v i)) * F s k * g s)
    (fun s => (∏ i, dev ν u s (v i)) * F s k * g s) ν

/-- The total size of the four parts of the overlap. -/
def size (ν : Measure S) (u : S → α → ℝ) (h : S → ℝ) (z : S × S) : ℝ :=
  |cross ν u z| + |side ν u h z.1| + |side ν u h z.2| + |center ν u h|

omit [IsProbabilityMeasure ν] in
theorem size_bounded (hu : ∀ a, Bounded fun s => u s a) (hh : Bounded h) :
    Bounded (size ν u h) :=
  (((cross_bounded hu).abs.add ((side_bounded hu hh).comp measurable_fst).abs).add
    ((side_bounded hu hh).comp measurable_snd).abs).add (.const _)

/-- One square is bounded by the mean of the partial exponential of the overlap
and a truncation error. -/
theorem partialExp_mul_tensor_le (hu : ∀ a, Bounded fun s => u s a)
    (hF : ∀ k, Bounded fun s => F s k) (hh : Bounded h) {M c : ℕ} (hM : Even M) (hc : c ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    partialExp M (t * center ν u h) *
        (t ^ c / c.factorial * tensor ν u F (fun s => partialExp M (t * side ν u h s)) c) ≤
      ∫ z, pair F z * partialExp M (t * overlap u h z) ∂ν.prod ν +
        ∫ z, |pair F z| * ∑ b ∈ Ico (M + 1) (4 * M + 1), (t * size ν u h z) ^ b / b.factorial
          ∂ν.prod ν := by
  set g : S → ℝ := fun s => partialExp M (t * side ν u h s) with hgdef
  have hg : Bounded g := partialExp_bounded (side_bounded hu hh) M t
  set K := partialExp M (t * center ν u h)
  have K0 : 0 ≤ K := (Real.exp_pos _).le.trans
    (exp_le_partialExp hM (min_le_right (t * center ν u h) 0) (min_le_left _ _))
  have g2 : Bounded fun z : S × S => g z.1 * g z.2 :=
    (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  have total : ∫ z, pair F z * (partialExp M (t * cross ν u z) * (g z.1 * g z.2)) ∂ν.prod ν =
      ∑ r ∈ range (M + 1), t ^ r / r.factorial * tensor ν u F g r := by
    have e (z : S × S) : pair F z * (partialExp M (t * cross ν u z) * (g z.1 * g z.2)) =
        ∑ r ∈ range (M + 1), t ^ r / r.factorial * (pair F z * cross ν u z ^ r * (g z.1 * g z.2)) := by
      rw [partialExp, sum_mul, mul_sum]
      exact sum_congr rfl fun r _ => by rw [mul_pow]; ring
    simp_rw [e]
    rw [integral_finsetSum _ fun r _ => ((((pair_bounded hF).mul ((cross_bounded hu).pow r)).mul
      g2).const_mul _).integrable _]
    exact sum_congr rfl fun r _ => by rw [integral_const_mul, integral_cross_pow ν hu hF hg r]
  have one : t ^ c / c.factorial * tensor ν u F g c ≤
      ∑ r ∈ range (M + 1), t ^ r / r.factorial * tensor ν u F g r :=
    single_le_sum (f := fun r => t ^ r / r.factorial * tensor ν u F g r)
      (fun r _ => mul_nonneg (by positivity) (tensor_nonneg _ _ _ _ _))
      (mem_range.2 (Nat.lt_succ_of_le hc))
  refine (mul_le_mul_of_nonneg_left one K0).trans ?_
  have tail : Bounded fun z : S × S => ∑ b ∈ Ico (M + 1) (4 * M + 1),
      (t * size ν u h z) ^ b / (b.factorial : ℝ) :=
    Bounded.sum _ fun b => (((size_bounded ν hu hh).const_mul t).pow b).div_const _
  have ov := (pair_bounded hF).mul (partialExp_bounded (overlap_bounded hu hh) M t)
  rw [← total, ← integral_const_mul, ← integral_add (ov.integrable _)
    (((pair_bounded hF).abs.mul tail).integrable _)]
  refine integral_mono ((((pair_bounded hF).mul ((partialExp_bounded (cross_bounded hu) M t).mul
    g2)).const_mul K).integrable _) ((ov.add ((pair_bounded hF).abs.mul tail)).integrable _)
    fun z => ?_
  have key := abs_prod_partialExp_sub_le M ![t * cross ν u z, t * side ν u h z.1,
    t * side ν u h z.2, t * center ν u h]
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, Fintype.card_fin, Matrix.cons_val] at key
  rw [show t * cross ν u z + t * side ν u h z.1 + t * side ν u h z.2 + t * center ν u h =
    t * overlap u h z by rw [overlap_split ν]; ring] at key
  simp_rw [abs_mul, abs_of_nonneg ht, ← mul_add] at key
  have k2 := mul_le_mul_of_nonneg_left key (abs_nonneg (pair F z))
  rw [← abs_mul] at k2
  have k3 := (le_abs_self _).trans k2
  simp only [size]
  have : K * (pair F z * (partialExp M (t * cross ν u z) * (g z.1 * g z.2))) =
      pair F z * (partialExp M (t * cross ν u z) * partialExp M (t * side ν u h z.1) *
        partialExp M (t * side ν u h z.2) * partialExp M (t * center ν u h)) := by
    simp only [hgdef, K]; ring
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
