module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Step

/-! The new average of a free label, lemma 8 of research/phase-diagram/work/deficit-merge.md.
The function under the average stays the same, so that only one average is present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open Finset MeasureTheory Function

variable {ι Ω 𝒰 : Type} [DecidableEq ι] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The label `i` is updated in the layer `j`. -/
def State.renew (s : State ι) (j : ℕ) (i : ι) : State ι := 
  ⟨s.blocks, Function.update s.time i j, s.edge⟩

namespace Tower

variable {S : Tower ι Ω μ}

/-- The readings with a new average at one label. -/
def renewDress (S : Tower ι Ω μ) (j : ℕ) (D : Dress ι Ω 𝒰) (i : ι) : Dress ι Ω 𝒰 :=
  { D with filter := update D.filter i (S.kernel j) }

/-- The error of one step in units of the size of the state. -/
def drift (S : Tower ι Ω μ) (j : ℕ) : ℝ :=
  2 * ((1 + S.norm) * (4 * S.moments) ^ S.moments *
    (S.tail j + √(S.gain j) * S.cut j ^ S.moments))

theorem drift_ge (hS : S.Good) (j : ℕ) : 12 * S.tail j ≤ S.drift j := by
  have h1 := S.tail_pos j
  have h2 := one_pos.trans_le (hS.cut j)
  have h3 : (12:ℝ) ≤ (4 * S.moments) ^ S.moments := by
    have h4 : (2:ℝ) ≤ S.moments := by exact_mod_cast hS.moments_two
    calc (12:ℝ) ≤ (4 * S.moments) ^ 2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hS.moments_two
  have h5 : (12:ℝ) ≤ (1 + S.norm) * (4 * S.moments) ^ S.moments := by nlinarith [hS.norm]
  have h6 : 0 ≤ √(S.gain j) * S.cut j ^ S.moments := by positivity
  unfold drift
  nlinarith

variable [Fintype ι] {H : Finset ι} {start : 𝒰 → ι → Ω → ℝ} {A : ℝ}
  {j e' : ℕ} {s : State ι} {D : Dress ι Ω 𝒰} {C : Finset (Option ι)} {i : ι}

omit [Fintype ι] in
theorem readings_renew (u : 𝒰) : S.readings (S.renewDress j D i) u =
    update (S.readings D u) (some i) (avg S.model.move (S.kernel j) (D.read u i)) := by
  funext k
  cases k with
  | none => rfl
  | some k =>
    by_cases e : k = i
    · subst e; simp only [readings, Dress.eval, renewDress, update_self]
    · rw [update_of_ne (by simpa using e)]
      simp only [readings, Dress.eval, renewDress, update_of_ne e]

theorem Valid.renew (V : S.Valid H start A j 2 0 s D) (hS : S.Good) (hj : 1 ≤ j)
    (hJ : j ≤ S.last) (hC : C ∈ s.blocks) (hi : some i ∈ C) :
    S.Valid H start A j 2 0 (s.renew j i) (S.renewDress j D i) := by
  have hp := hS.size_pos (s.time i)
  set x := S.size j / S.size (s.time i) with hx
  have hx0 : 0 < x := div_pos (hS.size_pos j) hp
  have hh : S.height (s.renew j i) (S.renewDress j D i) =
      update (S.height s D) i (x * S.height s D i) := by
    funext k
    by_cases e : k = i
    · subst e
      simp only [height, renewDress, State.renew, update_self]
      rw [hx]; field_simp
    · simp only [height, renewDress, State.renew, update_of_ne e]
  have hw : S.weight (s.renew j i) = x * S.weight s := by
    simp only [weight, State.renew]
    have h1 : ∏ k ∈ univ.erase i, S.size (update s.time i j k) =
        ∏ k ∈ univ.erase i, S.size (s.time k) :=
      prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.1 hk).1]
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun k => S.size (s.time k))
      (mem_univ i), update_self, h1, hx]
    field_simp
  refine ⟨V.family, fun k => ?_, V.total, fun u => ?_, V.keep, V.same, V.coef⟩
  · by_cases e : k = i
    · subst e
      simpa only [renewDress, State.renew, update_self] using (V.entry k).update hS hj hJ
    · simpa only [renewDress, State.renew, update_of_ne e] using V.entry k
  · have h1 := V.budget u
    have hd (B) (hB : B ∈ s.blocks.erase C) : some i ∉ B := fun k =>
      disjoint_left.1 (V.family.disjoint (mem_erase.1 hB).2 hC (mem_erase.1 hB).1) k hi
    rw [hh, hw]
    change |D.coef u| * ∏ C ∈ s.blocks, _ ≤ _
    rw [← mul_prod_erase _ _ hC, mass_scale hi, prod_congr rfl fun B hB =>
      mass_update (hd B hB) _]
    rw [← mul_prod_erase _ _ hC] at h1
    calc _ = x * (|D.coef u| * (mass (S.height s D) C *
          ∏ B ∈ s.blocks.erase C, mass (S.height s D) B)) := by ring
      _ ≤ x * (A * S.weight s) := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
theorem count_le_load {m : ι → ℕ} (hi : some i ∈ C) : m i ≤ load m C :=
  single_le_sum (f := fun k : Option ι => k.elim 1 m) (fun _ _ => Nat.zero_le _) hi

theorem Valid.home_le (V : S.Valid H start A j 2 0 s D) (hS : S.Good) (hC : C ∈ s.blocks) (u : 𝒰)
    {k : Option ι} (hk : k ∈ C) : Measurable[S.home j k] (S.readings D u k) := by
  cases k with
  | none => exact hS.extra_field
  | some k =>
    refine ((V.entry k).home' u).mono (S.model.field_mono (ball_mono _
      (Nat.mul_le_mul_right _ ?_))) le_rfl
    have h1 := count_le_load (m := D.count) hk
    have h2 := (single_le_sum (f := load D.count) (fun _ _ => Nat.zero_le _) hC).trans V.total
    omega

variable [IsProbabilityMeasure μ]

/-- One average of a reading of a free label is separated from the other readings. -/
theorem Valid.test_shift (V : S.Valid H start A j 2 0 s D) (hS : S.Good) {Z : Ω → ℝ} (hZ : S.Probe Z) (hJ : j ≤ S.last)
    (hC : C ∈ s.blocks) (hi : some i ∈ C) (hf : S.frame.free j C i) (u : 𝒰) {r : ℕ} (hr : 1 ≤ r)
    (hr' : r ≤ j) {X : Ω → ℝ} (hX : Tame X) (hX' : Measurable[S.home j (some i)] X)
    (mX : Mom μ (S.height s D i) X) {B : Finset (Option ι)} (hB : B ⊆ C.erase (some i)) :
    |∫ ω, (X ω - avg S.model.move (S.kernel r) X ω) * ∏ k ∈ B, (S.attach Z).readings D u k ω ∂μ| ≤
      S.drift j / 2 * (S.height s D i * mass (S.height s D) B) := by
  have hiB : some i ∉ B := fun k => (mem_erase.1 (hB k)).1 rfl
  have hBC : ∀ k ∈ B, k ∈ C := fun k hk => (mem_erase.1 (hB hk)).2
  have h1 : #B + 1 ≤ S.label := by
    have h1 := card_le_card hB
    have h2 := card_erase_add_one hi
    have h3 := V.card_le hC
    omega
  obtain ⟨E,hZE,hsep⟩ := hZ.separate
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨T,η,hT,hη,het,htail,hb⟩ := hsep j r hr hr' hJ
  have hl (k) (hk : k ∈ B) : Measurable[S.observe E j k] ((S.attach Z).readings D u k) := by
    cases k with
    | none => exact hZE
    | some a => exact V.home_le hS hC u (hBC (some a) hk)
  refine (separate_test (home := S.observe E j) (D := S.moments) S.model.measure (hS.bound r)
    hiB hX hX' (V.tested_tame hS hZ u) hl (V.height_pos hS i) (fun k _ => V.height_pos hS k)
    mX (fun k _ => (V.entry k).moment u) (Nat.mul_le_mul_left 2 h1) (hS.cut j) (hS.deep j)
    (hS.gain_pos j) hZ.pairs hT hη het htail
    fun F a hF hF' G b hG hn hG' => hb C i hi hf B hB F a hF hF' G b
      fun k hk => ⟨hG k hk, hn k hk, hG' k hk⟩).trans_eq ?_
  unfold drift tail
  ring

theorem Valid.shift_le (V : S.Valid H start A j 2 0 s D) (hS : S.Good) (hJ : j ≤ S.last)
    (hC : C ∈ s.blocks) (hi : some i ∈ C) (hf : S.frame.free j C i) (u : 𝒰) {r : ℕ} (hr : 1 ≤ r)
    (hr' : r ≤ j) {X : Ω → ℝ} (hX : Tame X) (hX' : Measurable[S.home j (some i)] X)
    (mX : Mom μ (S.height s D i) X) {B : Finset (Option ι)} (hB : B ⊆ C.erase (some i)) :
    |∫ ω, (X ω - avg S.model.move (S.kernel r) X ω) * ∏ k ∈ B, S.readings D u k ω ∂μ| ≤
      S.drift j / 2 * (S.height s D i * mass (S.height s D) B) :=
  V.test_shift hS hS.probe hJ hC hi hf u hr hr' hX hX' mX hB

theorem Valid.test_renew_error (V : S.Valid H start A j 2 0 s D) (hS : S.Good) {Z : Ω → ℝ} (hZ : S.Probe Z) (hj : 1 ≤ j)
    (hJ : j ≤ S.last) (hC : C ∈ s.blocks) (hi : some i ∈ C) (hf : S.frame.free j C i) (u : 𝒰) :
    |cum μ ((S.attach Z).readings D u) C - cum μ ((S.attach Z).readings ((S.attach Z).renewDress j D i) u) C| ≤
      S.drift j * (S.unit ^ #C * mass (S.height s D) C) := by
  have hm := one_pos.trans_le hS.moments_one
  have hh := V.height_pos hS
  have hd : 0 < S.drift j := by
    have := drift_ge hS j
    have := S.tail_pos j
    linarith
  set F := D.read u i
  have E := V.entry i
  have E' := E.update hS hj hJ
  have tX : Tame (avg S.model.move (D.filter i) F) := V.tested_tame hS hZ u (some i)
  have tY : Tame (avg S.model.move (S.kernel j) F) := S.model.tame (E'.lip_avg hS u)
  have hl := V.card_le hC
  have hc : D.count i ≤ S.label := (count_le_load hi).trans
    ((single_le_sum (f := load D.count) (fun _ _ => Nat.zero_le _) hC).trans V.total)
  have e : cum μ ((S.attach Z).readings D u) C - cum μ ((S.attach Z).readings ((S.attach Z).renewDress j D i) u) C =
      cum μ (update ((S.attach Z).readings D u) (some i) fun ω => avg S.model.move (D.filter i) F ω -
        avg S.model.move (S.kernel j) F ω) C := by
    rw [readings_renew, ← cum_update_sub (V.tested_tame hS hZ u) hi tX tY]
    congr 2
    exact (update_eq_self (some i) ((S.attach Z).readings D u)).symm
  rw [e]
  refine (Tested.abs_cum_small (D := S.moments) (H := fun k => S.moments * S.height s D k) hi
    (Nat.mul_le_mul_left 2 hl) hd.le (mul_pos hm (hh i)) ?_ fun B hB => ?_).trans
      (mul_le_mul_of_nonneg_left (hS.price_le hh hl) hd.le)
  · have k0 := V.tested hS hZ u (C.erase (some i))
    refine ⟨fun k => ?_, by rw [update_of_ne (by simp)]; exact k0.2.1, fun k hk => ?_⟩
    · by_cases e : k = some i
      · subst e; rw [update_self]; exact tX.sub tY
      · rw [update_of_ne e]; exact k0.1 k
    · rw [update_of_ne (mem_erase.1 hk).1]; exact k0.2.2 k hk
  have hiB : some i ∉ B := fun k => (mem_erase.1 (hB k)).1 rfl
  rw [update_self]
  have e1 (ω : Ω) : (avg S.model.move (D.filter i) F ω - avg S.model.move (S.kernel j) F ω) *
      ∏ k ∈ B, update ((S.attach Z).readings D u) (some i) (fun ω => avg S.model.move (D.filter i) F ω -
        avg S.model.move (S.kernel j) F ω) k ω =
      (avg S.model.move (D.filter i) F ω - avg S.model.move (S.kernel j)
        (avg S.model.move (D.filter i) F) ω) * ∏ k ∈ B, (S.attach Z).readings D u k ω -
      (avg S.model.move (S.kernel j) F ω - avg S.model.move (D.filter i)
        (avg S.model.move (S.kernel j) F) ω) * ∏ k ∈ B, (S.attach Z).readings D u k ω := by
    rw [prod_congr rfl fun k hk => by rw [update_of_ne fun e : k = some i => hiB (e ▸ hk)],
      avg_comm S.model.move_comm (S.kernel j) (D.filter i) F]
    ring
  have hM : 0 < mass (S.height s D) B := mass_pos fun k _ => hh k
  have tP : Tame fun ω => ∏ k ∈ B, (S.attach Z).readings D u k ω := .prod _ fun k _ => V.tested_tame hS hZ u k
  have tXX : Tame (avg S.model.move (S.kernel j) (avg S.model.move (D.filter i) F)) :=
    tX.avg (fun z => (S.model.measure z).measurable) _
  have tYY : Tame (avg S.model.move (D.filter i) (avg S.model.move (S.kernel j) F)) :=
    tY.avg (fun z => (S.model.measure z).measurable) _
  simp only [e1]
  rw [integral_sub ((tX.sub tXX).mul tP).integrable ((tY.sub tYY).mul tP).integrable]
  have b1 := V.test_shift hS hZ hJ hC hi hf u hj le_rfl tX (V.home_le hS hC u hi) (E.moment u) hB
  have b2 : |∫ ω, (avg S.model.move (S.kernel j) F ω - avg S.model.move (D.filter i)
      (avg S.model.move (S.kernel j) F) ω) * ∏ k ∈ B, (S.attach Z).readings D u k ω ∂μ| ≤
        S.drift j / 2 * (S.height s D i * mass (S.height s D) B) := by
    rcases E.filter with e2 | ⟨hr, e2⟩
    · rw [e2, avg_single]
      simp only [sub_self, zero_mul, integral_zero, abs_zero]
      have := hh i
      positivity
    · rw [e2]
      refine V.test_shift hS hZ hJ hC hi hf u hr E.time tY ?_ ?_ hB
      · refine (E'.home' u).mono (S.model.field_mono (ball_mono _
          (Nat.mul_le_mul_right _ ?_))) le_rfl
        omega
      · refine (E'.moment u).mono ?_ (E'.height_pos hS).le
        exact mul_le_mul_of_nonneg_left (hS.size_anti E.time)
          (mul_pos E.pos (one_pos.trans_le hS.norm)).le
  have h3 : S.height s D i * mass (S.height s D) B ≤ S.moments * S.height s D i *
      mass (fun k => S.moments * S.height s D k) B := by
    refine mul_le_mul (le_mul_of_one_le_left (hh i).le hS.moments_one) ?_ hM.le
      (mul_pos hm (hh i)).le
    refine prod_le_prod₀ (fun k _ => ?_) fun k _ => ?_ <;> cases k with
    | none => simp
    | some k => first
      | exact (hh k).le
      | exact le_mul_of_one_le_left (hh k).le hS.moments_one
  refine (abs_sub _ _).trans ((add_le_add b1 b2).trans ?_)
  rw [← add_mul, add_halves]
  exact mul_le_mul_of_nonneg_left h3 hd.le

theorem Valid.renew_error (V : S.Valid H start A j 2 0 s D) (hS : S.Good) (hj : 1 ≤ j)
    (hJ : j ≤ S.last) (hC : C ∈ s.blocks) (hi : some i ∈ C) (hf : S.frame.free j C i) (u : 𝒰) :
    |cum μ (S.readings D u) C - cum μ (S.readings (S.renewDress j D i) u) C| ≤
      S.drift j * (S.unit ^ #C * mass (S.height s D) C) :=
  V.test_renew_error hS hS.probe hj hJ hC hi hf u

/-- The change of the value at the update of one free label. -/
theorem Valid.test_renew (V : S.Valid H start A j 2 0 s D) (hS : S.Good) {Z : Ω → ℝ} (hZ : S.Probe Z) (hj : 1 ≤ j)
    (hJ : j ≤ S.last) (hC : C ∈ s.blocks) (hi : some i ∈ C) (hf : S.frame.free j C i)
    [Fintype 𝒰] (a : 𝒰 → ℝ) :
    |value μ (S.attach Z).model.move (S.attach Z).extra a s.blocks D -
      value μ (S.attach Z).model.move (S.attach Z).extra a s.blocks ((S.attach Z).renewDress j D i)| ≤
        (∑ u, |a u|) * (S.drift j * (S.unit ^ S.label * (A * S.weight s))) := by
  rw [value, value, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hd : 0 ≤ S.drift j := by
    have := drift_ge hS j
    have := S.tail_pos j
    linarith
  have h := V.block_test hS hZ u hC hd (V.test_renew_error hS hZ hj hJ hC hi hf u)
  refine le_of_eq_of_le (congrArg _ (congrArg _ ?_)) h
  change D.coef u * _ = _
  rw [← mul_prod_erase _ _ hC]
  congr 2
  refine prod_congr rfl fun B hB => ?_
  refine (congrArg (fun G => cum μ G B) (readings_renew u)).trans (cum_other (fun k => ?_) _)
  exact disjoint_left.1 (V.family.disjoint (mem_erase.1 hB).2 hC (mem_erase.1 hB).1) k hi

theorem Valid.renew_value (V : S.Valid H start A j 2 0 s D) (hS : S.Good) (hj : 1 ≤ j)
    (hJ : j ≤ S.last) (hC : C ∈ s.blocks) (hi : some i ∈ C) (hf : S.frame.free j C i)
    [Fintype 𝒰] (a : 𝒰 → ℝ) :
    |value μ S.model.move S.extra a s.blocks D -
      value μ S.model.move S.extra a s.blocks (S.renewDress j D i)| ≤
        (∑ u, |a u|) * (S.drift j * (S.unit ^ S.label * (A * S.weight s))) :=
  V.test_renew hS hS.probe hj hJ hC hi hf a

end Tower

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
