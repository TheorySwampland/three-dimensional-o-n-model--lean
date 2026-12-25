module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Dress

/-! The invariants of one label under the steps of the merging: the cut-off reading of a label
which stays, the product of two cut-off readings, and the new average. Lemmas 7 and 8 of
research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open Finset MeasureTheory

theorem ball_subset {x y : Site} {r r' s : ℕ} (h : ∀ c, |x c - y c| ≤ (s:ℤ)) (hr : r + s ≤ r') :
    ball x r ⊆ ball y r' := fun z hz c => by
  have h1 := abs_le.1 (hz c)
  have h2 := abs_le.1 (h c)
  exact abs_le.2 ⟨by omega, by omega⟩

theorem ball_mono (x : Site) {r r' : ℕ} (h : r ≤ r') : ball x r ⊆ ball x r' :=
  ball_subset (s := 0) (fun c => by simp) h

variable {ι Ω 𝒰 : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem avg_single (S : Calculus μ) (F : Ω → ℝ) : avg S.move (Finsupp.single 0 1) F = F := by
  funext ω
  rw [avg, Finsupp.support_single _ one_ne_zero, sum_singleton, S.move_zero]
  simp

theorem Calculus.lip_avg (S : Calculus μ) {a b : ℝ} {F : Ω → ℝ} (h : S.Lip a F) (ha : 0 ≤ a)
    {θ : Site →₀ ℝ} (hθ : ∑ z ∈ θ.support, |θ z| ≤ b) : S.Lip (b * a) (avg S.move θ F) := by
  refine S.mono (mul_le_mul_of_nonneg_right hθ ha) ?_
  have (s : Finset Site) : S.Lip ((∑ z ∈ s, |θ z|) * a) fun ω => ∑ z ∈ s, θ z * F (S.move z ω) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using S.zero
    | insert z s hz ih =>
      simp only [sum_insert hz, add_mul]
      exact S.add (S.smul _ (S.shift z h)) ih
  exact this _

theorem Calculus.avg_home (S : Calculus μ) {F : Ω → ℝ} {x : Site} {r r' s : ℕ}
    (h : Measurable[S.field (ball x r)] F) {θ : Site →₀ ℝ}
    (hθ : ∀ z ∈ θ.support, ∀ c, |z c| ≤ (s:ℤ)) (hr : r + s ≤ r') :
    Measurable[S.field (ball x r')] (avg S.move θ F) := by
  refine Finset.measurable_sum _ fun z hz => ?_
  refine Measurable.const_mul ?_ _
  refine (S.field_move z h).mono (S.field_mono fun y hy c => ?_) le_rfl
  have h1 := abs_le.1 (hy c)
  have h2 := abs_le.1 (hθ z hz c)
  rw [Pi.sub_apply] at h1
  exact abs_le.2 ⟨by omega, by omega⟩

theorem centre_measurable {Ω : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} (h : Measurable[m] F) :
    Measurable[m] (centre μ F) :=
  (measurable_id.sub_const _ : Measurable fun x : ℝ => x - ∫ ω, F ω ∂μ).comp h

variable [IsProbabilityMeasure μ]

theorem mean_centre {F : Ω → ℝ} (h : Tame F) : ∫ ω, centre μ F ω ∂μ = 0 := by
  simp only [centre]
  rw [integral_sub h.integrable (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_self]

theorem abs_centre_clip_le {F : Ω → ℝ} (h : Tame F) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    |centre μ (clip T F) ω| ≤ 2 * T := by
  have h1 := abs_clip_le_cut hT F ω
  have h2 : |∫ ω, clip T F ω ∂μ| ≤ T := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono (h.clip T).abs.integrable (integrable_const T)
      fun ω => abs_clip_le_cut hT F ω).trans_eq ?_
    simp
  have h3 := abs_sub (clip T F ω) (∫ ω, clip T F ω ∂μ)
  rw [centre]; linarith

theorem Mom.mul_left {F G : Ω → ℝ} {A H : ℝ} (hG : Mom μ H G) (hF : Tame F) (hG' : Tame G)
    (h : ∀ ω, |F ω| ≤ A) : Mom μ (A * H) fun ω => F ω * G ω := fun p hp => by
  have h1 : ∫ ω, |F ω * G ω| ^ p ∂μ ≤ ∫ ω, A ^ p * |G ω| ^ p ∂μ := by
    refine integral_mono ((hF.mul hG').abs.pow p).integrable
      ((hG'.abs.pow p).integrable.const_mul _) fun ω => ?_
    beta_reduce
    rw [abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h ω) p) (by positivity)
  refine h1.trans ?_
  rw [integral_const_mul, show (p:ℝ) * (A * H) = A * (p * H) by ring, mul_pow]
  by_cases hA : 0 ≤ A
  · exact mul_le_mul_of_nonneg_left (hG p hp) (by positivity)
  · obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
    exact absurd ((abs_nonneg _).trans (h ω)) hA

namespace Tower

variable {S : Tower ι Ω μ} {j e e' r : ℕ} {x : Site} {a : ℝ} {m : ℕ} {θ : Site →₀ ℝ}
  {F : 𝒰 → Ω → ℝ}

/-- The cut-off of a reading of a label. -/
def trim (S : Tower ι Ω μ) (j r : ℕ) (a : ℝ) (θ : Site →₀ ℝ) (F : 𝒰 → Ω → ℝ) (u : 𝒰) : Ω → ℝ :=
  centre μ (clip (S.cut j * (a * S.norm * S.size r)) (avg S.model.move θ (F u)))

variable [DecidableEq ι]

omit [IsProbabilityMeasure μ] in
theorem Entry.height_pos (h : S.Entry j e e' r x a m θ F) (hS : S.Good) :
    0 < a * S.norm * S.size r :=
  mul_pos (mul_pos h.pos (one_pos.trans_le hS.norm)) (hS.size_pos r)

omit [IsProbabilityMeasure μ] in
theorem Entry.lip_avg (h : S.Entry j e e' r x a m θ F) (hS : S.Good) (u : 𝒰) :
    S.model.Lip (S.norm * a) (avg S.model.move θ (F u)) := by
  refine S.model.lip_avg (h.lip u) h.pos.le ?_
  rcases h.filter with rfl | ⟨-, rfl⟩
  · simpa [Finsupp.support_single] using hS.norm
  · exact hS.bound r

omit [IsProbabilityMeasure μ] in
theorem Entry.cut_pos (h : S.Entry j e e' r x a m θ F) (hS : S.Good) :
    0 < S.cut j * (a * S.norm * S.size r) :=
  mul_pos (one_pos.trans_le (hS.cut j)) (h.height_pos hS)

omit [IsProbabilityMeasure μ] in
theorem Entry.trim_tame (h : S.Entry j e e' r x a m θ F) (hS : S.Good) (u : 𝒰) :
    Tame (S.trim j r a θ F u) := ((S.model.tame (h.lip_avg hS u)).clip _).centre μ

omit [IsProbabilityMeasure μ] in
theorem Entry.trim_lip (h : S.Entry j e e' r x a m θ F) (hS : S.Good) (u : 𝒰) :
    S.model.Lip (S.norm * a) (S.trim j r a θ F u) :=
  S.model.sub_const _ (S.model.clip _ (h.cut_pos hS).le (h.lip_avg hS u))

theorem Entry.trim_le (h : S.Entry j e e' r x a m θ F) (hS : S.Good) (u : 𝒰) (ω : Ω) :
    |S.trim j r a θ F u ω| ≤ 2 * (S.cut j * (a * S.norm * S.size r)) :=
  abs_centre_clip_le (S.model.tame (h.lip_avg hS u)) (h.cut_pos hS).le ω

theorem Entry.trim_moment (h : S.Entry j e e' r x a m θ F) (hS : S.Good) (u : 𝒰) :
    Mom μ (2 * (a * S.norm * S.size r)) (S.trim j r a θ F u) :=
  have t := S.model.tame (h.lip_avg hS u)
  ((h.moment u).clip t (h.cut_pos hS).le).centre (t.clip _)

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
theorem Entry.trim_home (h : S.Entry j e e' r x a m θ F) (u : 𝒰) :
    Measurable[S.model.field (ball x ((3 * m - e') * S.radius j))] (S.trim j r a θ F u) :=
  centre_measurable (clip_measurable (h.home' u) _)

/-- A label which stays after a splitting. -/
theorem Entry.trim (h : S.Entry j 2 2 r x a m θ F) (hS : S.Good) :
    S.Entry j 2 2 r x (2 * S.norm * a) m (Finsupp.single 0 1) (S.trim j r a θ F) where
  time := h.time
  pos := mul_pos (by linarith [hS.norm]) h.pos
  lip u := S.model.mono (by nlinarith [h.pos, hS.norm]) (h.trim_lip hS u)
  mean u := mean_centre ((S.model.tame (h.lip_avg hS u)).clip _)
  filter := .inl rfl
  moment u := by
    rw [avg_single]
    refine (h.trim_moment hS u).mono ?_ (mul_nonneg two_pos.le (h.height_pos hS).le)
    rw [show 2 * S.norm * a * S.norm * S.size r = S.norm * (2 * (a * S.norm * S.size r)) by ring]
    exact le_mul_of_one_le_left (mul_nonneg two_pos.le (h.height_pos hS).le) hS.norm
  count := h.count
  home := h.trim_home
  home' u := by rw [avg_single]; exact h.trim_home u

variable {r' m' : ℕ} {y : Site} {b : ℝ} {η : Site →₀ ℝ} {G : 𝒰 → Ω → ℝ}

/-- The merged label of a close pair. -/
theorem Entry.product (h : S.Entry j 2 2 r x a m θ F) (k : S.Entry j 2 2 r' y b m' η G)
    (hS : S.Good) (hr : r ≤ r') (hx : Near (S.radius j) x y) :
    S.Entry j 2 2 r' y (8 * S.cut j * S.norm ^ 2 * a * b * S.size r) (m + m')
      (Finsupp.single 0 1) fun u => centre μ fun ω => S.trim j r a θ F u ω * S.trim j r' b η G u ω := by
  have hn := one_pos.trans_le hS.norm
  have hc := one_pos.trans_le (hS.cut j)
  have hs := hS.size_pos r
  have hs' := hS.size_pos r'
  have ha := h.pos
  have hb := k.pos
  have hh : ∀ u, Measurable[S.model.field (ball y ((3 * (m + m') - 2) * S.radius j))]
      (centre μ fun ω => S.trim j r a θ F u ω * S.trim j r' b η G u ω) := fun u => by
    refine centre_measurable ?_
    refine Measurable.mul ?_ ?_
    · refine (h.trim_home u).mono (S.model.field_mono (ball_subset (s := S.radius j)
        (fun c => ?_) ?_)) le_rfl
      · have := hx c
        rw [← Int.cast_abs] at this
        exact_mod_cast this
      · have h1 := h.count
        have h2 := k.count
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
    · refine (k.trim_home u).mono (S.model.field_mono (ball_mono y ?_)) le_rfl
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨k.time, by positivity, fun u => ?_, fun u => ?_, .inl rfl, fun u => ?_, by
    have := h.count; omega, hh, fun u => by rw [avg_single]; exact hh u⟩
  · refine S.model.mono ?_ (S.model.sub_const _
      (S.model.mul (h.trim_lip hS u) (k.trim_lip hS u) (h.trim_le hS u) (k.trim_le hS u)))
    have h1 : S.size r' ≤ S.size r := hS.size_anti hr
    calc 2 * (S.cut j * (a * S.norm * S.size r)) * (S.norm * b) +
          2 * (S.cut j * (b * S.norm * S.size r')) * (S.norm * a) =
          2 * (S.cut j * S.norm ^ 2 * a * b) * (S.size r + S.size r') := by ring
      _ ≤ 2 * (S.cut j * S.norm ^ 2 * a * b) * (4 * S.size r) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · exact mean_centre ((h.trim_tame hS u).mul (k.trim_tame hS u))
  · rw [avg_single]
    refine (((k.trim_moment hS u).mul_left (h.trim_tame hS u) (k.trim_tame hS u)
      (h.trim_le hS u)).centre ((h.trim_tame hS u).mul (k.trim_tame hS u))).mono ?_ (by positivity)
    calc 2 * (2 * (S.cut j * (a * S.norm * S.size r)) * (2 * (b * S.norm * S.size r'))) =
          1 * (8 * S.cut j * S.norm ^ 2 * a * b * S.size r * S.size r') := by ring
      _ ≤ S.norm * (8 * S.cut j * S.norm ^ 2 * a * b * S.size r * S.size r') :=
          mul_le_mul_of_nonneg_right hS.norm (by positivity)
      _ = _ := by ring

omit [IsProbabilityMeasure μ] in
/-- A label with a new average. -/
theorem Entry.update (h : S.Entry j 2 e' r x a m θ F) (hS : S.Good) (hj : 1 ≤ j)
    (hJ : j ≤ S.last) : S.Entry j 2 0 j x a m (S.kernel j) F where
  time := le_rfl
  pos := h.pos
  lip := h.lip
  mean := h.mean
  filter := .inr ⟨hj, rfl⟩
  moment u := hS.moment j hj hJ a _ h.pos (h.lip u) (h.mean u)
  count := h.count
  home := h.home
  home' u := by
    refine S.model.avg_home (h.home u) (hS.kernel j) ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by have := h.count; omega)

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
theorem Entry.weaken (h : S.Entry j e e' r x a m θ F) {f f' : ℕ} (hf : f ≤ e) (hf' : f' ≤ e') :
    S.Entry j f f' r x a m θ F :=
  { h with
    home := fun u => (h.home u).mono (S.model.field_mono
      (ball_mono x (Nat.mul_le_mul_right _ (by omega)))) le_rfl
    home' := fun u => (h.home' u).mono (S.model.field_mono
      (ball_mono x (Nat.mul_le_mul_right _ (by omega)))) le_rfl }

omit [IsProbabilityMeasure μ] in
/-- The passage to the next layer. -/
theorem Entry.next (h : S.Entry j 0 0 r x a m θ F) (hS : S.Good) :
    S.Entry (j+1) 2 2 r x a m θ F := by
  have k : (3 * m - 0) * S.radius j ≤ (3 * m - 2) * S.radius (j+1) := by
    have h1 := hS.radius j
    have h2 := h.count
    calc (3 * m - 0) * S.radius j ≤ ((3 * m - 2) * 3) * S.radius j :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (3 * m - 2) * (3 * S.radius j) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  exact { h with
    time := h.time.trans (Nat.le_succ j)
    home := fun u => (h.home u).mono (S.model.field_mono (ball_mono x k)) le_rfl
    home' := fun u => (h.home' u).mono (S.model.field_mono (ball_mono x k)) le_rfl }

end Tower

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
