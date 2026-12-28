module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection

/-!
# A fixed template with a positive slowly varying reading

The comparison is iterated at doubling endpoints. The intervening radii
retain a common prediction bound, so every integer is covered.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Calibration

/-- Every later integer lies on an interval with controlled lower endpoint. -/
theorem cover_doubling {P : ℕ → Prop} {t : ℕ} (ht : 0 < t) (h₀ : P t)
    (step : ∀ n, t ≤ n → P n → P (2 * n)) (k : ℕ) (hk : t ≤ k) :
    ∃ n, t ≤ n ∧ n ≤ k ∧ k ≤ 2 * n ∧ P n := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨t, le_rfl, le_rfl, by omega, h₀⟩
  | succ k _ ih =>
    obtain ⟨n, hn, hnk, hk, hP⟩ := ih
    by_cases h : k + 1 ≤ 2 * n
    · exact ⟨n, hn, by omega, h, hP⟩
    · exact ⟨2 * n, by omega, by omega, by omega, step n hn hP⟩

/-- The same observable controls the prediction at every large radius. -/
structure Reference (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (ε H : ℝ) (V : Observable) (r t : ℕ) : Prop where
  admissible : Admissible c V
  support : DependsOn V (box r : Set Site)
  radius : 0 < r
  start : r ≤ t
  positive : ∀ n, t ≤ n → 0 < antipodal ν Δ c V n
  bound : ∀ n, t ≤ n →
    PredictionBound ε r n V (2 * H * antipodal ν Δ c V n)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {c : Part} {ε C H θ e M : ℝ} {V : Observable} {r t : ℕ}

namespace Reference

private theorem interval (h : Tolerance ε C H θ e) (hb : BoxComparison ν Δ c ε C e r t)
    (hV : Admissible c V) (hs : DependsOn V (box r : Set Site))
    {n : ℕ} (hn : t ≤ n) (hp : 0 < antipodal ν Δ c V n)
    (hm : PredictionBound ε r n V (H * antipodal ν Δ c V n))
    (k : ℕ) (hnk : n ≤ k) (hk : k ≤ 2 * n) :
    (1 - θ) * antipodal ν Δ c V n ≤ antipodal ν Δ c V k ∧
    (k : ℝ) ^ 3 * prediction V k ≤ H / 2 * antipodal ν Δ c V n := by
  obtain ⟨h₁, h₂⟩ := hb n hn V hV hs _ hm k hnk hk
  have hle : e * (H * antipodal ν Δ c V n) ≤ θ * antipodal ν Δ c V n := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.error_height hp.le
  rw [abs_of_pos hp] at h₂
  constructor
  · linarith [(abs_le.mp (h₁.trans hle)).1]
  · rw [← mul_assoc, ← add_mul] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right h.half hp.le)

theorem of_start (h : Tolerance ε C H θ e) (hb : BoxComparison ν Δ c ε C e r t)
    (hV : Admissible c V) (hs : DependsOn V (box r : Set Site))
    (hr : 0 < r) (ht : r ≤ t) (hp : 0 < antipodal ν Δ c V t)
    (hm : PredictionBound ε r t V (H * antipodal ν Δ c V t)) :
    Reference ν Δ c ε H V r t := by
  let w := antipodal ν Δ c V
  let P := fun n => 0 < w n ∧ PredictionBound ε r n V (H * w n)
  have hhalf (n k : ℕ) (hn : t ≤ n) (hP : P n) (hnk : n ≤ k) (hk : k ≤ 2 * n) :
      w n / 2 ≤ w k := by
    have hq : 1 / 2 ≤ 1 - θ := by linarith [h.quarter]
    have hi := (interval h hb hV hs hn hP.1 hP.2 k hnk hk).1
    exact le_trans (by rw [one_div, inv_mul_eq_div])
      ((mul_le_mul_of_nonneg_right hq hP.1.le).trans hi)
  have step (n : ℕ) (hn : t ≤ n) (hP : P n) : P (2 * n) := by
    have hn' := hr.trans_le (ht.trans hn)
    have h₁ := hhalf n (2 * n) hn hP (by omega) le_rfl
    have h₂ := (interval h hb hV hs hn hP.1 hP.2 _ (by omega : n ≤ 2 * n) le_rfl).1
    refine ⟨(half_pos hP.1).trans_le h₁, hP.2.double h.exponent.le hn' ?_ ?_⟩
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h.attenuation hP.1.le).trans h₂) h.height.le
    · intro k hnk hk
      refine (interval h hb hV hs hn hP.1 hP.2 k hnk hk).2.trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h₁ h.height.le
  have all (k : ℕ) (hk : t ≤ k) :
      0 < w k ∧ PredictionBound ε r k V (2 * H * w k) := by
    obtain ⟨n, hn, hnk, hk', hP⟩ := cover_doubling (P := P)
      (hr.trans_le ht) ⟨hp, hm⟩ step k hk
    have h₁ := hhalf n k hn hP hnk hk'
    have hold : H * w n ≤ 2 * H * w k := by
      rw [mul_comm 2 H, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) h.height.le
    refine ⟨(half_pos hP.1).trans_le h₁,
      hP.2.extend_preserving h.exponent.le (hr.trans_le (ht.trans hn)) hnk hold ?_⟩
    intro i hni hi
    refine (interval h hb hV hs hn hP.1 hP.2 i hni (hi.trans hk')).2.trans ?_
    exact (mul_le_mul_of_nonneg_right (half_le_self h.height.le) hP.1.le).trans hold
  exact ⟨hV, hs, hr, ht, fun n hn => (all n hn).1, fun n hn => (all n hn).2⟩

theorem eventually_pos (h : Reference ν Δ c ε H V r t) :
    ∀ᶠ n in atTop, 0 < antipodal ν Δ c V n :=
  eventually_atTop.2 ⟨t, h.positive⟩

/-- The control factor can be made arbitrarily close to constant on compact
ratio intervals once the reference is fixed. -/
theorem slow (h : Reference ν Δ c ε H V r t)
    (hH : 0 < H) (hf : FiniteComparison ν Δ c ε C) :
    Slow (antipodal ν Δ c V) := by
  refine RelativeDoubling.slow ?_ h.eventually_pos
  intro d hd
  obtain ⟨K, _, hK⟩ := hf (d / (2 * H)) (by positivity)
  filter_upwards [eventually_ge_atTop t, eventually_ge_atTop (K * r)]
    with n hn hn' k hnk hk
  have hu := (hK r h.radius n hn' V h.admissible h.support _ (h.bound n hn) k hnk hk).1
  rwa [← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hu

/-- A finite set of radii before the original lower endpoint is harmless.
This allows later comparisons to start at the actual support of the template. -/
theorem lower_radius {s : ℕ} (h : Reference ν Δ c ε H V r t)
    (hε : 0 < ε) (hH : 0 < H) (hf : FiniteComparison ν Δ c ε C)
    (hs : 0 < s) (hsr : s ≤ r) (hV : DependsOn V (box s : Set Site)) :
    ∃ t', Reference ν Δ c ε H V s t' := by
  let w := antipodal ν Δ c V
  obtain ⟨M, hM⟩ := PredictionBound.exists_bound ε s r V
  have heq := positiveFactor_eventuallyEq h.eventually_pos
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ε) / w n) atTop (𝓝 0) := by
    refine (((h.slow hH hf).congr heq.symm).tendsto_rpow_neg_div
      (positiveFactor_pos _) hε).congr' ?_
    filter_upwards [heq] with n hn
    exact congrArg (_ / ·) hn
  have hlim' : Tendsto (fun n : ℕ => ((r : ℝ) / n) ^ ε * M / w n) atTop (𝓝 0) := by
    have h₀ := hlim.const_mul ((r : ℝ) ^ ε * M)
    rw [mul_zero] at h₀
    refine h₀.congr' (.of_forall fun n => ?_)
    dsimp only
    rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity)]
    ring
  obtain ⟨t', ht'⟩ := eventually_atTop.1
    (hlim'.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 2 * H)))
  refine ⟨max t t', h.admissible, hV, hs, hsr.trans (h.start.trans (le_max_left _ _)),
    fun n hn => h.positive n (le_trans (le_max_left _ _) hn), ?_⟩
  intro n hn
  obtain ⟨hnt, hnt'⟩ := max_le_iff.mp hn
  have hpos : 0 < w n := h.positive n hnt
  have hold := ((div_lt_iff₀ hpos).mp (ht' n hnt')).le
  refine ⟨(h.bound n hnt).nonneg, fun k hsk hkn => ?_⟩
  rcases le_total r k with hrk | hkr
  · exact (h.bound n hnt).bound k hrk hkn
  · have hmul := mul_le_mul_of_nonneg_left (hM.bound k hsk hkr)
      (show 0 ≤ ((r : ℝ) / n) ^ ε by positivity)
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      mul_comm ((r : ℝ) / n), div_mul_div_cancel₀ (by exact_mod_cast h.radius.ne')] at hmul
    exact hmul.trans hold

/-- Every sufficiently large width works as a fixed reference. -/
theorem templates (h : Tolerance ε C H θ e) (hM : 2 * M ≤ H)
    (hf : FiniteComparison ν Δ c ε C) (hs : TemplateStart ν Δ B z c ε M) :
    ∀ᶠ R : ℕ+ in atTop, ∃ t, Reference ν Δ c ε H
      (template Δ B z R (polarization c)) R.val t := by
  obtain ⟨K₀, hK₀, hstep⟩ := hf e h.error
  obtain ⟨K, hK, hstart⟩ := hs (1 / 2) (by norm_num) K₀
  filter_upwards [hstart] with R hR
  let V := template Δ B z R (polarization c)
  let r := 16 * R.val
  have hr : 0 < r := Nat.mul_pos (by decide) R.pos
  have hRr : R.val ≤ r := Nat.le_mul_of_pos_left _ (by decide)
  have hrt : r ≤ K * r := Nat.le_mul_of_pos_left _ (hK₀.trans_le hK)
  have hsV : DependsOn V (box R.val : Set Site) := template_dependsOn _ _ _ _ _
  have hb : 1 / 2 ≤ antipodal ν Δ c V (K * r) := by
    have hh : |antipodal ν Δ c V (K * r) - 1| ≤ 1 / 2 := hR.2
    linarith [(abs_le.mp hh).1]
  have hbound : M ≤ H * antipodal ν Δ c V (K * r) := by
    linarith [mul_le_mul_of_nonneg_left hb h.height.le]
  have hV := of_start h ((hstep r hr).later (Nat.mul_le_mul_right r hK))
    (admissible_template Δ B z R c) (dependsOn_box_mono hRr hsV)
    hr hrt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hb) (hR.1.mono hbound)
  exact hV.lower_radius h.exponent h.height hf R.pos hRr hsV

end Reference
end Calibration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
