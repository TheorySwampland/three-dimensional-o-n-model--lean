module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Price a move on a pair of physical shoulders by the height of
the move on each side. The common smaller pair needs no regularity
beyond the properties already carried by guarded rails. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse UniqueCFT.Geometry.Pulse.Short MeasureTheory Set

variable {L B ε m ρ s x : ℝ} {i j : Pair L} {G : ℝ → ℝ}

theorem support_depth {f : ℝ → ℝ} (hf : ∀ y, depth L y ≤ m → f y = 0)
    (hx : x ∈ tsupport f) : m ≤ depth L x := by
  have h : Continuous (depth L) := continuous_id.min (continuous_const.sub continuous_id)
  have hs : Function.support f ⊆ {t | m ≤ depth L t} :=
    fun t ht => le_of_not_gt fun hlt => ht (hf t hlt.le)
  exact closure_minimal hs (isClosed_le continuous_const h) hx

theorem area_bound {f : ℝ → ℝ} (hL : 0 ≤ L) (hc : Continuous f)
    (ho : ∀ x, x ∉ Ioo 0 L → f x = 0) (hb : ∀ x ∈ Ioo 0 L, f x ≤ B) :
    (∫ x, f x) ≤ L * B := by
  have hfi : IntegrableOn f (Ioo 0 L) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hbi : IntegrableOn (fun _ => B) (Ioo 0 L) := integrableOn_const (by simp)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho]
  refine (setIntegral_mono_on hfi hbi measurableSet_Ioo hb).trans_eq ?_
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hL, smul_eq_mul]

theorem area_le (hu : ∀ x ∈ Ioo 0 L, j.val.g x - i.val.g x ≤ B)
    (hl : ∀ x ∈ Ioo 0 L, i.val.k x - j.val.k x ≤ B) :
    area i j ≤ 2 * (L * B) := by
  rw [two_mul]
  exact add_le_add
    (area_bound i.val.length (j.val.g_cont.sub i.val.g_cont)
      (fun x hx => by rw [j.val.g_out x hx, i.val.g_out x hx, sub_self]) hu)
    (area_bound i.val.length (i.val.k_cont.sub j.val.k_cont)
      (fun x hx => by rw [i.val.k_out x hx, j.val.k_out x hx, sub_self]) hl)

theorem first_clearance (t : Tracks j.val ε m)
    (hρ : 0 < ρ) (hs : ρ ≤ 2) (hn : ρ ^ 2 ≤ 2 * ε * 2) (hm : ρ ≤ m)
    (h : i ≤ j)
    (he : ∀ x, depth L x ≤ m → i.val.g x = j.val.g x ∧ i.val.k x = j.val.k x) :
    Clearance i j ρ 2 := by
  refine ⟨h, fun x hx => t.first_room hρ hs hn (hm.trans ?_),
    fun x hx => t.swap.first_room hρ hs hn (hm.trans ?_)⟩
  · exact support_depth (f := j.val.g - i.val.g)
      (fun y hy => sub_eq_zero.mpr (he y hy).1.symm) hx
  · exact support_depth (f := i.val.k - j.val.k)
      (fun y hy => sub_eq_zero.mpr (he y hy).2) hx

/-- Each term of the signed comparison is paid from the initial
profile, even when the smaller common pair has corners. -/
theorem Ledger.small (b : Ledger G) {v : ℝ} (h : b.Signed i j v)
    (t : Tracks i.val ε m) (u : Tracks j.val ε m)
    (hρ : 0 < ρ) (hd : ∃ k : ℤ, ρ = 2 * 2 ^ k)
    (hs : ρ ≤ 2) (hn : ρ ^ 2 ≤ 2 * ε * 2) (hm : ρ ≤ m)
    (hB : 0 ≤ B) (hb : ∀ x ∈ Ioo 0 L,
      |i.val.g x - j.val.g x| ≤ B ∧ |i.val.k x - j.val.k x| ≤ B) :
    |v| ≤ G ρ / (2 * ρ) * (2 * (L * B)) := by
  have he (x : ℝ) (hx : depth L x ≤ m) :
      i.val.g x = j.val.g x ∧ i.val.k x = j.val.k x := by
    refine ⟨(t.top.stationary x hx).trans (u.top.stationary x hx).symm, ?_⟩
    have hki : 2 - i.val.k x = 0 := t.bottom.stationary x hx
    have hkj : 2 - j.val.k x = 0 := u.bottom.stationary x hx
    linarith only [hki, hkj]
  apply b.abs_le h
  · apply b.step hρ two_pos hd (first_clearance t hρ hs hn hm (meet_left i j) ?_)
    · apply area_le
      · intro x hx
        change i.val.g x - min (i.val.g x) (j.val.g x) ≤ B
        rw [← max_sub_sub_left, sub_self]
        exact max_le hB (_root_.abs_le.mp (hb x hx).1).2
      · intro x hx
        change max (i.val.k x) (j.val.k x) - i.val.k x ≤ B
        rw [← max_sub_sub_right, sub_self, ← neg_sub]
        exact max_le hB (neg_le.mp (_root_.abs_le.mp (hb x hx).2).1)
    · intro x hx
      exact ⟨min_eq_left (he x hx).1.le, max_eq_left (he x hx).2.ge⟩
  · apply b.step hρ two_pos hd (first_clearance u hρ hs hn hm (meet_right i j) ?_)
    · apply area_le
      · intro x hx
        change j.val.g x - min (i.val.g x) (j.val.g x) ≤ B
        rw [← max_sub_sub_left, sub_self, ← neg_sub]
        exact max_le (neg_le.mp (_root_.abs_le.mp (hb x hx).1).1) hB
      · intro x hx
        change max (i.val.k x) (j.val.k x) - j.val.k x ≤ B
        rw [← max_sub_sub_right, sub_self]
        exact max_le (_root_.abs_le.mp (hb x hx).2).2 hB
    · intro x hx
      exact ⟨min_eq_right (he x hx).1.ge, max_eq_right (he x hx).2.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
