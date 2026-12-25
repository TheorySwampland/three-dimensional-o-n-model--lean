module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Small

/-! The tables before the first report, slow/start.md: the low cumulants with a density of nearly
full mass stay close to those without it, and the tables corrected to the third order have small
second moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start

open Finset MeasureTheory
open Table.Partition
open Deficit.Tensor (joint)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {R : ℕ} {w : ℝ}

theorem scaled_tame (R : ℕ) (S : Finset Site) (v : ↥S) : Tame (scaled i j ν R S v) := by
  have h := Model.lip_tame (Model.amp_lip (i := i) (j := j) v.val)
  have h1 := h.mul (Tame.const (√(unit i j ν R))⁻¹)
  exact h1

/-- One marked slot. -/
def one {r : ℕ} (b l : Fin r) : Bool := decide (l = b)

theorem marks_one {r : ℕ} (b : Fin r) : marks (one b) = 1 := by
  simp [marks, one, filter_eq']

theorem act_one (τ : ℤ) (u : ℝ) {r : ℕ} (b : Fin r) (T : (Fin r → ↥(slab 1 w R)) → ℝ)
    (x : Fin r → ↥(slab 1 w R)) : act (slots (inside w R τ u) (one b)) T x =
      inside w R τ u (x b) * T x := by
  refine (act_diag _ T x).trans (congrArg (· * T x) ?_)
  rw [prod_eq_single b]
  · simp [one]
  · intro l _ hl; simp [one, hl]
  · intro h; exact absurd (mem_univ b) h

/-- The first clause. -/
theorem start_low {g : SpinConfiguration N → ℝ} (hg : Density ν.toMeasure g) {t θ ε : ℝ} {m k : ℕ}
    {τ : ℤ} {u : ℝ} (h : Small (state ν.toMeasure) (scaled i j ν R (slab 1 w R)) (inside w R τ u) t θ m k)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hθ : 0 ≤ θ) (hε : 2 * √(1 - ∫ σ, g σ ∂ν.toMeasure) ≤ ε) (hε1 : ε ≤ 1)
    (hm : 6 ≤ m) (hk : 2 ≤ k) {r : ℕ} (hr : 1 ≤ r) (hr3 : r ≤ 3) (b : Fin r) :
    Deficit.Tensor.square (Deficit.Tensor.restrict b (band (slab 1 w R) τ u R) fun x =>
      joint (tilted ν.toMeasure g) (scaled i j ν R (slab 1 w R)) x - zero i j ν R (slab 1 w R) x) ≤
        ε * (6 ^ 9 * θ) := by
  classical
  have : Nonempty (Fin r) := ⟨b⟩
  have h1 := shift_size (J := Fin r) hg (scaled_tame R (slab 1 w R)) h ht hθ hε hε1 (one b)
    (by rw [Fintype.card_fin]; omega) (by rw [marks_one]; omega)
  rw [prod_fac, marks_one, pow_one, Fintype.card_fin] at h1
  have e : (Deficit.Tensor.restrict b (band (slab 1 w R) τ u R) fun x =>
      joint (tilted ν.toMeasure g) (scaled i j ν R (slab 1 w R)) x - zero i j ν R (slab 1 w R) x) =
        act (slots (inside w R τ u) (one b)) fun x => joint (tilted ν.toMeasure g)
          (scaled i j ν R (slab 1 w R)) x - joint (state ν.toMeasure) (scaled i j ν R (slab 1 w R)) x := by
    funext x
    rw [act_one, Deficit.Tensor.restrict, inside]
    split_ifs
    · rw [one_mul]; rfl
    · rw [zero_mul]
  rw [e]
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hε0)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hθ
  have hr1' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr3' : (r:ℝ) ≤ 3 := by exact_mod_cast hr3
  calc (2 * (r:ℝ)) ^ (3 * r) * t ^ r ≤ 6 ^ 9 * 1 := by
        refine mul_le_mul ?_ (pow_le_one₀ ht ht1) (by positivity) (by positivity)
        exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
    _ = _ := mul_one _

open scoped Classical in
/-- The second clause. -/
theorem start_gram {g : SpinConfiguration N → ℝ} (hg : Density ν.toMeasure g) {t θ : ℝ} {m m' : ℕ}
    {τ : ℤ} {u : ℝ} (h : Small (state ν.toMeasure) (scaled i j ν R (slab 1 w R)) (inside w R τ u) t θ m 4)
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hε : 2 * √(1 - ∫ σ, g σ ∂ν.toMeasure) ≤ 1) (hm : 2 * m' ≤ m)
    (hm3 : 3 ≤ m') {r : ℕ} (hr : 2 * r ≤ m') (b : Fin r) :
    Schatten.norm 4 (gram (state ν.toMeasure) fun x : {x : Fin r → ↥(slab 1 w R) //
      x b ∈ band (slab 1 w R) τ u R} => Deficit.Tensor.third (tilted ν.toMeasure g)
        (scaled i j ν R (slab 1 w R)) x.val) ≤
          ((4 * r * (2 * (2 * m' : ℝ) ^ 3 * t)) ^ r * θ) ^ 2 := by
  have hQ := scaled_tame (i := i) (j := j) (ν := ν) R (slab 1 w R)
  have ht' : 0 ≤ 2 * (2 * m' : ℝ) ^ 3 * t := by positivity
  have h1 : Density ν.toMeasure fun _ => (1:ℝ) := density_one
  have hl : LinearOn (state ν.toMeasure) (scaled i j ν R (slab 1 w R)) := by
    rw [state_eq]; exact h1.linear hQ
  have hs1 : state ν.toMeasure (fun _ => 1) = 1 := by rw [state_eq]; exact h1.one
  have hm2 : marks (Sum.elim (one b) (one b)) = 2 := by rw [marks_double, marks_one]
  have h2 := Small.third_gram (J := Fin r) (h.shift (k' := 2) hg hQ ht hθ hε hm hm3 (by norm_num)) ht' hθ
    hl hs1 (one b) (fun A hA => h.rest (k' := 2) hg hQ ht hθ hε hm hm3 (by norm_num)
      (Sum.elim (one b) (one b)) hm2.le (by rw [Fintype.card_sum, Fintype.card_fin]; omega) A hA)
    (by rw [Fintype.card_fin]; exact hr) (by rw [marks_one])
  have h3 := isCross_four.equiv h2 leftPart rightPart
  have e (x y : Fin r → ↥(slab 1 w R)) : bend (fun l : Fin r ⊕ Fin r => l.isLeft = true)
      (act (slots (inside w R τ u) (Sum.elim (one b) (one b))) (pairMean (fun n => n ≤ 3)
        (tilted ν.toMeasure g) (scaled i j ν R (slab 1 w R)) (state ν.toMeasure))) (leftPart x)
          (rightPart y) = inside w R τ u (x b) * inside w R τ u (y b) *
            state ν.toMeasure fun σ => Deficit.Tensor.third (tilted ν.toMeasure g)
              (scaled i j ν R (slab 1 w R)) x σ * Deficit.Tensor.third (tilted ν.toMeasure g)
                (scaled i j ν R (slab 1 w R)) y σ := by
    have one_prod (z : Fin r → ↥(slab 1 w R)) :
        ∏ l, (if one b l = true then inside w R τ u (z l) else 1) = inside w R τ u (z b) := by
      rw [prod_eq_single b]
      · simp [one]
      · intro l _ hl; simp [one, hl]
      · intro h; exact absurd (mem_univ b) h
    rw [bend_elim, third_eq, third_eq]
    refine (act_diag _ _ _).trans ?_
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (one_prod x) (one_prod y)) rfl
  simp only [e] at h3
  have h4 := four_restrict h3 (fun x => x b ∈ band (slab 1 w R) τ u R) fun x y hx => by
    rw [show inside w R τ u (x b) = 0 from ite_eq_right hx]; ring
  have h5 := (four_iff.1 h4).2
  rw [prod_fac, marks_one, pow_one, Fintype.card_fin] at h5
  refine (le_of_eq ?_).trans (h5.trans (le_of_eq ?_))
  · congr 1
    funext x y
    change _ = inside w R τ u (x.1 b) * inside w R τ u (y.1 b) * _
    rw [show inside w R τ u (x.1 b) = 1 from ite_eq_left x.2,
      show inside w R τ u (y.1 b) = 1 from ite_eq_left y.2, one_mul, one_mul]
    rfl
  · rw [mul_pow (4 * (r:ℝ)), pow_mul', mul_pow, mul_pow]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start
end
