module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The matched sixteenth moment under arbitrary extra exterior weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open MeasureTheory Finset

namespace Frame

variable {Ω I ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {T : Frame Ω I ι} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → ℝ} {K : ℝ} {x y : I} {R r : ℕ}

private theorem replace_moment {V Y : Ω → ℝ} (hy : Test Y 1) (c : Fin 2)
    (hw : ∀ {F : Ω → ℝ} {M : ℝ}, Test F M → T.Away x r F →
      (∫ ω, T.spin x c ω * F ω ∂μ) = ∫ ω, V ω * F ω ∂μ)
    (he : T.Away x r Y) (A : Finset ι) (ha : ∀ k ∈ A, r < T.d x (T.site k)) :
    moment μ (T.table A) (fun ω => V ω * Y ω) 16 =
      moment μ (T.table A) (fun ω => T.spin x c ω * Y ω) 16 := by
  unfold moment
  simp only [replace_mean hy c hw he ha]

private theorem far (h : T.Budget μ G K x R) {A : Finset ι} (c : Fin 2)
    {Y : Ω → ℝ} (hy : Test Y 1) (he : T.Away x R Y)
    (ha : ∀ k ∈ A, R/2 < T.d x (T.site k)) :
    moment μ (T.table A) (fun ω => T.spin x c ω * Y ω) 16 ≤ (K * G R)^16 / 2 := by
  have ht : R/2 ≤ R := Nat.div_le_self _ _
  have hd : T.d x x + R/2 ≤ R := by simpa only [T.self, zero_add] using ht
  obtain ⟨V,hv,_,hw⟩ := h.wall x (R/2) hd c
  rw [← replace_moment hy c hw (he.inner hd) A ha]
  have hm := (hv.mul hy).moment_le μ (T.table_meas A) 16
  rw [mul_one] at hm
  refine hm.trans ?_
  have hp := pow_le_pow_left₀ (mul_nonneg zero_le_two (h.pos _ ht).le) (h.bound R le_rfl) 16
  rw [mul_pow] at hp
  linarith only [hp,show 0 ≤ G (R/2)^16 by positivity]

private theorem reveal (h : T.Budget μ G K x R) [DecidableEq ι]
    (ih : ∀ y r, T.d x y + r ≤ R → r < R → T.Predicts μ G K y r)
    {A : Finset ι} {k : ι} (hk : k ∈ A) (hnear : T.d x (T.site k) ≤ R/2)
    (hmin : ∀ j ∈ A, T.d x (T.site k) ≤ T.d x (T.site j)) (c : Fin 2)
    {Y : Ω → ℝ} (hy : Test Y 1) (he : T.Away x R Y)
    (hb : moment μ (T.table (A.erase k)) (fun ω => T.spin x c ω * Y ω) 16 ≤
      (K*G R)^16) :
    moment μ (T.table A) (fun ω => T.spin x c ω * Y ω) 16 ≤
      moment μ (T.table (A.erase k)) (fun ω => T.spin x c ω * Y ω) 16 +
      price * T.cost G x R k * (K * G R)^16 := by
  let d := T.d x (T.site k)
  let r := d/4
  let Z := fun ω => T.spin x c ω * Y ω
  have h0 : T.d x x + R ≤ R := by simp [T.self]
  obtain ⟨h₁,h₂,h₃⟩ := h.amp x R h0 k hnear

  have hh : ∃ F : Ω → ℝ, Test F (G r) ∧
      (∀ B ⊆ A, moment μ (T.table B) F 16 = moment μ (T.table B) Z 16) ∧
      moment μ (T.table (A.erase k)) (T.channel k) 16 ≤ (K*G r)^16 ∧
      moment μ (T.table (A.erase k)) (fun ω => F ω*T.channel k ω) 16 ≤ (K*G r^2)^16 := by
    by_cases hd : d < 2
    · have hr : r = 0 := by unfold r; omega
      have hz : Test Z 1 := by simpa only [mul_one] using (T.test x c).mul hy
      have hs : Test (T.channel k) 1 := T.test _ _
      refine ⟨Z,hz.mono (by rw [hr]; exact h.initial),fun _ _ => rfl,?_,?_⟩
      · rw [hr]
        exact (hs.moment_le μ (T.table_meas _) 16).trans
          (pow_le_pow_left₀ zero_le_one (one_le_mul_of_one_le_of_one_le h.one h.initial) 16)
      · have hf := (hz.mul hs).moment_le μ (T.table_meas (A.erase k)) 16
        rw [one_mul] at hf
        rw [hr]
        exact hf.trans (pow_le_pow_left₀ zero_le_one
          (one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ h.initial)) 16)
    have hdR : d ≤ R/2 := hnear
    have hc : T.d x (T.site k) + r ≤ R := by change d+r ≤ R; unfold r; omega
    have hi := ih _ r hc (by unfold r; omega)
    have hr : T.d x x + r ≤ R := by rw [T.self]; unfold r; omega
    obtain ⟨V,hv,hv',hw⟩ := h.wall x r hr c
    have hf : Test (fun ω => V ω * Y ω) (G r) := by simpa only [mul_one] using hv.mul hy
    have hf' : T.Away (T.site k) r (fun ω => V ω * Y ω) :=
      (hv'.separated (by change r+1+r < d; unfold r; omega)).mul (he.inner hc)
    refine ⟨_,hf,?_,hi.single _ _,hi.multiple _ _ hf hf' (h.pos _ (by omega))⟩
    intro B hB
    exact replace_moment hy c hw (he.inner hr) B fun j hj =>
      lt_of_lt_of_le (show r < d by unfold r; omega) (hmin _ (hB hj))
  obtain ⟨F,hf,heq,hs,hfs⟩ := hh
  have ha := heq (A.erase k) (erase_subset _ _)
  rw [cost,ite_eq_left hnear]
  change moment μ (T.table A) Z 16 ≤ moment μ (T.table (A.erase k)) Z 16 + _
  rw [← heq A (Subset.refl _), ← ha]
  exact (T.update A hk).expense hf h₁ h₂ h₃ h.one (h.pos _ le_rfl) (h.individual _ hnear)
    (ha.le.trans hb) hs hfs

/-- Reports are exposed from the outside in. Removing the closest one
leaves both the old and the new table blind to the smaller cube. -/
theorem Budget.predicts (h : T.Budget μ G K x R) : T.Predicts μ G K x R := by
  classical
  induction R using Nat.strong_induction_on generalizing x with
  | ind R ih =>
    have hi (y : I) (r : ℕ) (hr : T.d x y + r ≤ R) (hr' : r < R) :
        T.Predicts μ G K y r := ih r hr' (h.inner hr)
    intro A c Y hy he
    let M := (K*G R)^16
    let Z := fun ω => T.spin x c ω * Y ω
    have hm : 0 ≤ M := by unfold M; positivity
    have hu (B : Finset ι) : M/2 + price * (∑ k ∈ B, T.cost G x R k) * M ≤ M := by
      linarith only [mul_le_mul_of_nonneg_right (h.partial B) hm]
    suffices hv : moment μ (T.table A) Z 16 ≤
        M/2 + price * (∑ k ∈ A, T.cost G x R k) * M from hv.trans (hu A)
    induction A using Finset.strongInductionOn with
    | _ A step =>
      by_cases hall : ∀ k ∈ A, R/2 < T.d x (T.site k)
      · apply (far h c hy he hall).trans
        exact le_add_of_nonneg_right (mul_nonneg
          (mul_nonneg price_nonneg (sum_nonneg fun _ _ => cost_nonneg ..)) hm)
      obtain ⟨l,hl⟩ := not_forall.mp hall
      obtain ⟨hl,hu'⟩ := not_imp.mp hl
      have hl' := le_of_not_gt hu'
      obtain ⟨k,hk,hmin⟩ := exists_min_image A (fun k => T.d x (T.site k)) ⟨l,hl⟩
      have hh := step (A.erase k) (erase_ssubset hk)
      have hr := reveal h hi hk ((hmin l hl).trans hl') hmin c hy he (hh.trans (hu _))
      refine hr.trans ((add_le_add hh le_rfl).trans_eq ?_)
      rw [← sum_erase_add _ (T.cost G x R) hk]
      unfold M
      ring

theorem Budget.single (h : T.Budget μ G K x R) (A : Finset ι) (c : Fin 2) :
    moment μ (T.table A) (T.spin x c) 16 ≤ (K*G R)^16 :=
  h.predicts.single A c

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
