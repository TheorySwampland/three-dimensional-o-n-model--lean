module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Tail
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Data.Finsupp.Defs

/-! Finite weighted averages over moves which preserve the measure, section 二 of
research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open MeasureTheory Finset

variable {Ω : Type}

/-- The average of the moved functions with the weights `θ`. -/
def avg (move : Site → Ω → Ω) (θ : Site →₀ ℝ) (F : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ z ∈ θ.support, θ z * F (move z ω)

theorem avg_comm {move : Site → Ω → Ω} (h : ∀ z w ω, move z (move w ω) = move w (move z ω))
    (θ ψ : Site →₀ ℝ) (F : Ω → ℝ) : avg move θ (avg move ψ F) = avg move ψ (avg move θ F) := by
  ext ω
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun z _ => by rw [h, mul_left_comm]

theorem avg_sub (move : Site → Ω → Ω) (θ : Site →₀ ℝ) (F G : Ω → ℝ) :
    avg move θ (fun ω => F ω - G ω) = fun ω => avg move θ F ω - avg move θ G ω := by
  ext ω; simp only [avg, mul_sub, sum_sub_distrib]

theorem abs_avg_le (move : Site → Ω → Ω) (θ : Site →₀ ℝ) {F : Ω → ℝ} {A : ℝ}
    (h : ∀ ω, |F ω| ≤ A) (ω : Ω) : |avg move θ F ω| ≤ (∑ z ∈ θ.support, |θ z|) * A := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

variable [MeasurableSpace Ω] {μ : Measure Ω} {move : Site → Ω → Ω}
  {F G : Ω → ℝ} {D : ℕ} {H : ℝ}

theorem Tame.comp (hF : Tame F) {T : Ω → Ω} (hT : Measurable T) : Tame fun ω => F (T ω) := by
  obtain ⟨A, hA⟩ := hF.2
  exact ⟨hF.1.comp hT, A, fun ω => hA _⟩

theorem Tame.avg (hF : Tame F) (hm : ∀ z, Measurable (move z)) (θ : Site →₀ ℝ) :
    Tame (avg move θ F) := Tame.sum _ fun z _ => (Tame.const _).mul (hF.comp (hm z))

theorem mean_move (hF : Tame F) {T : Ω → Ω} (hT : MeasurePreserving T μ μ) :
    ∫ ω, F (T ω) ∂μ = ∫ ω, F ω ∂μ := by
  have := integral_map (μ := μ) hT.measurable.aemeasurable (f := F) hF.1.aestronglyMeasurable
  rw [hT.map_eq] at this
  exact this.symm

variable [IsProbabilityMeasure μ]

theorem mean_avg (hF : Tame F) (hm : ∀ z, MeasurePreserving (move z) μ μ) (θ : Site →₀ ℝ) :
    ∫ ω, avg move θ F ω ∂μ = (∑ z ∈ θ.support, θ z) * ∫ ω, F ω ∂μ := by
  unfold avg
  rw [integral_finsetSum _ fun z _ => ((Tame.const _).mul (hF.comp (hm z).measurable)).integrable,
    sum_mul]
  exact sum_congr rfl fun z _ => by rw [integral_const_mul, mean_move hF (hm z)]

/-- The size of a sum. -/
theorem size_sum {κ : Type*} (s : Finset κ) {X : κ → Ω → ℝ} {h : κ → ℝ}
    (hX : ∀ z ∈ s, Tame (X z)) (hh : ∀ z ∈ s, 0 < h z) (hs : ∀ z ∈ s, Size μ D (h z) (X z)) :
    Size μ D (∑ z ∈ s, h z) fun ω => ∑ z ∈ s, X z ω := by
  intro p h1 hp
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [zero_pow (by omega : p ≠ 0)]
  set S := ∑ z ∈ s, h z
  have hS : 0 < S := sum_pos hh hne
  have hone : ∑ z ∈ s, h z / S = 1 := by rw [← sum_div]; exact div_self hS.ne'
  have ht (z) (hz : z ∈ s) : Tame fun ω => h z / S * (|X z ω| ^ p * ((h z) ^ p)⁻¹) :=
    (Tame.const _).mul (((hX z hz).abs.pow p).mul (.const _))
  have point (ω : Ω) : |∑ z ∈ s, X z ω| ^ p ≤
      S ^ p * ∑ z ∈ s, h z / S * (|X z ω| ^ p * ((h z) ^ p)⁻¹) := by
    have e : ∑ z ∈ s, |X z ω| = S * ∑ z ∈ s, h z / S * (|X z ω| / h z) := by
      rw [mul_sum]
      refine sum_congr rfl fun z hz => ?_
      have := (hh z hz).ne'
      field_simp
    refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans_eq e) p).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Real.pow_arith_mean_le_arith_mean_pow s _ _
      (fun z hz => div_nonneg (hh z hz).le hS.le) hone
      (fun z hz => div_nonneg (abs_nonneg _) (hh z hz).le) p).trans_eq ?_
    simp only [div_pow, div_eq_mul_inv (|X _ ω| ^ p)]
  refine (integral_mono ((Tame.sum s hX).abs.pow p).integrable
    ((Tame.const _).mul (Tame.sum s ht)).integrable point).trans ?_
  rw [integral_const_mul, integral_finsetSum s fun z hz => (ht z hz).integrable]
  refine mul_le_of_le_one_right (by positivity) (le_of_le_of_eq (sum_le_sum fun z hz => ?_) hone)
  rw [integral_const_mul, integral_mul_const, ← div_eq_mul_inv]
  exact mul_le_of_le_one_right (div_nonneg (hh z hz).le hS.le)
    (div_le_one_of_le₀ (hs z hz p h1 hp) (pow_nonneg (hh z hz).le p))

theorem Size.add (hF : Tame F) (hG : Tame G) {H' : ℝ} (hH : 0 < H) (hH' : 0 < H')
    (h : Size μ D H F) (h' : Size μ D H' G) : Size μ D (H + H') fun ω => F ω + G ω := by
  have := size_sum (μ := μ) (D := D) (univ : Finset Bool) (X := fun b => bif b then F else G)
    (h := fun b => bif b then H else H') (fun b _ => by cases b <;> assumption)
    (fun b _ => by cases b <;> assumption) fun b _ => by cases b <;> assumption
  simpa using this

omit [IsProbabilityMeasure μ] in
theorem Size.scale (h : Size μ D H F) (c : ℝ) : Size μ D (|c| * H) fun ω => c * F ω :=
  fun p h1 hp => by
    simp only [abs_mul, mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h p h1 hp) (by positivity)

theorem Size.avg (hF : Tame F) (hm : ∀ z, MeasurePreserving (move z) μ μ) (θ : Site →₀ ℝ)
    (hH : 0 < H) (h : Size μ D H F) :
    Size μ D ((∑ z ∈ θ.support, |θ z|) * H) (avg move θ F) := by
  rw [sum_mul]
  refine size_sum θ.support (fun z _ => (Tame.const _).mul (hF.comp (hm z).measurable))
    (fun z hz => mul_pos (abs_pos.2 (Finsupp.mem_support_iff.1 hz)) hH) fun z _ => ?_
  refine Size.scale (F := fun ω => F (move z ω)) (fun p h1 hp => ?_) (θ z)
  exact (mean_move (hF.abs.pow p) (hm z)).trans_le (h p h1 hp)

theorem Size.sub_avg (hF : Tame F) (hm : ∀ z, MeasurePreserving (move z) μ μ) {θ : Site →₀ ℝ}
    {Λ : ℝ} (hΛ : ∑ z ∈ θ.support, |θ z| ≤ Λ) (hH : 0 < H) (h : Size μ D H F) :
    Size μ D ((1 + Λ) * H) fun ω => F ω - Cumulant.avg move θ F ω := by
  have h0 : 0 ≤ ∑ z ∈ θ.support, |θ z| := sum_nonneg fun _ _ => abs_nonneg _
  rcases h0.eq_or_lt with e | hpos
  · have hz (ω : Ω) : Cumulant.avg move θ F ω = 0 := sum_eq_zero fun z hz => by
      rw [abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 e.symm z hz), zero_mul]
    simp only [hz, sub_zero]
    exact h.mono le_rfl (by nlinarith) hH.le
  · have h1 := (Size.avg hF hm θ hH h).scale (-1)
    rw [abs_neg, abs_one, one_mul] at h1
    have h2 := Size.add hF ((Tame.const (-1)).mul (hF.avg (fun z => (hm z).measurable) θ)) hH
      (mul_pos hpos hH) h h1
    simp only [neg_one_mul, ← sub_eq_add_neg] at h2
    exact h2.mono le_rfl (by nlinarith) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
