module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Gradient

/-! The two-point function stays comparable with its axial value in a small
cube around a doubling scale, large-charge/tensorhardy.md, section on axis sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis

open MeasureTheory

/-- Unit steps inside a cube of radius `d` around `p`. -/
theorem walk {G : Site → ℝ} {p : Site} {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ (x : Site) (m : Fin 3), (∀ i, (x i - p i).natAbs ≤ d) → |G (x + Pi.single m 1) - G x| ≤ ε)
    {w : Site} (hw : ∀ i, (w i - p i).natAbs ≤ d) : |G w - G p| ≤ 3 * d * ε := by
  have key (n : ℕ) : ∀ w : Site, (∀ i, (w i - p i).natAbs ≤ d) → ∑ i, (w i - p i).natAbs = n →
      |G w - G p| ≤ n * ε := by
    induction n with
    | zero =>
      intro w _ hs
      have he : w = p := by
        funext i
        have := (Finset.sum_eq_zero_iff.mp hs) i (Finset.mem_univ i)
        omega
      rw [he]
      simp
    | succ n ih =>
      intro w hw hs
      obtain ⟨i,_,hi⟩ : ∃ i ∈ Finset.univ, (w i - p i).natAbs ≠ 0 := by
        by_contra! hc
        rw [Finset.sum_eq_zero hc] at hs
        omega
      have aux (s : ℤ) (hs' : (w i + s - p i).natAbs + 1 = (w i - p i).natAbs) :
          |G (w + Pi.single i s) - G p| ≤ n * ε ∧ ∀ l, ((w + Pi.single i s : Site) l - p l).natAbs ≤ d := by
        have hb (l : Fin 3) : ((w + Pi.single i s : Site) l - p l).natAbs ≤ d := by
          by_cases hl : l = i
          · subst l
            have := hw i
            rw [Pi.add_apply,Pi.single_eq_same]
            omega
          · rw [Pi.add_apply,Pi.single_eq_of_ne hl,add_zero]
            exact hw l
        refine ⟨ih _ hb ?_,hb⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs ⊢
        have he : ∑ l ∈ Finset.univ.erase i, ((w + Pi.single i s : Site) l - p l).natAbs =
            ∑ l ∈ Finset.univ.erase i, (w l - p l).natAbs := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Pi.add_apply,Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl),add_zero]
        rw [he,Pi.add_apply,Pi.single_eq_same]
        omega
      have hc : ((n + 1 : ℕ) : ℝ) * ε = ε + n * ε := by push_cast; ring
      rw [hc]
      rcases lt_or_gt_of_ne (show w i ≠ p i by omega) with hl | hl
      · obtain ⟨hu,_⟩ := aux 1 (by omega)
        have h1 := hG w i hw
        rw [abs_sub_comm] at h1
        exact (abs_sub_le _ _ _).trans (add_le_add h1 hu)
      · obtain ⟨hu,hb⟩ := aux (-1) (by omega)
        have h1 := hG _ i hb
        rw [add_assoc,← Pi.single_add,neg_add_cancel,Pi.single_zero,add_zero] at h1
        exact (abs_sub_le _ _ _).trans (add_le_add h1 hu)
  refine (key _ w hw rfl).trans (mul_le_mul_of_nonneg_right ?_ hε)
  have hs : ∑ i, (w i - p i).natAbs ≤ ∑ _i : Fin 3, d :=
    Finset.sum_le_sum fun i _ => by have := hw i; omega
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
  exact_mod_cast hs

/-- At a doubling scale the kernel is at least half its axial value in a cube
of proportional size, for a width depending only on the doubling constant. -/
theorem IsReading.near (K : ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {φ : Spin N → ℝ} {T : Site → ℝ},
      IsReading ν φ T → ∀ (s : ℕ) (w : Site), T (axis (s / 8)) ≤ K * T (axis s) →
        ‖w - axis s‖ ≤ δ * s → |T w - T (axis s)| ≤ T (axis s) / 2 := by
  let L := max K 1
  have hL : 1 ≤ L := le_max_right _ _
  have hδ : 0 < 1 / (288 * L) := by positivity
  refine ⟨1 / (288 * L),hδ,?_,?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  intro N ν φ T h s w hK hw
  have ht := h.nonneg (axis s)
  have hK' : T (axis (s / 8)) ≤ L * T (axis s) :=
    hK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  let d := ⌊1 / (288 * L) * s⌋₊
  have hd : (d : ℝ) ≤ 1 / (288 * L) * s := Nat.floor_le (by positivity)
  have hb (i : Fin 3) : (w i - axis s i).natAbs ≤ d := by
    have hi := (norm_le_pi_norm (w - axis s) i).trans hw
    rw [Pi.sub_apply,Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at hi
    exact Nat.le_floor hi
  rcases Nat.eq_zero_or_pos d with hz | hz
  · have he : w = axis s := by
      funext i
      have := hb i
      rw [hz] at this
      omega
    rw [he,sub_self,abs_zero]
    positivity
  have hs : 288 * (d : ℝ) ≤ s := by
    have h1 : 1 / (288 * L) * (s : ℝ) ≤ 1 / 288 * s :=
      mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by norm_num) (by linarith)) (Nat.cast_nonneg _)
    linarith
  have hs' : 288 * d ≤ s := by exact_mod_cast hs
  have hp : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  let ε := 48 / (s : ℝ) * T (axis (s / 8))
  have hε : 0 ≤ ε := mul_nonneg (by positivity) (h.nonneg _)
  have hG (x : Site) (m : Fin 3) (hx : ∀ i, (x i - axis s i).natAbs ≤ d) :
      |T (x + Pi.single m 1) - T x| ≤ ε := by
    have h0 := hx 0
    rw [show axis s 0 = s by simp [axis]] at h0
    have hn : ((s / 2 : ℕ) : ℝ) ≤ ‖x‖ := by
      refine le_trans ?_ (norm_le_pi_norm x 0)
      rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
      exact_mod_cast (show s / 2 ≤ (x 0).natAbs by omega)
    have hg := h.gradient (R := s / 2) (by omega) hn m
    rw [Nat.div_div_eq_div_mul] at hg
    refine hg.trans (mul_le_mul_of_nonneg_right ?_ (h.nonneg _))
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hp]
    exact_mod_cast (show 16 * s ≤ 48 * (s / 2) by omega)
  refine (walk hε hG hb).trans ?_
  calc
    3 * (d : ℝ) * ε ≤ 3 * (1 / (288 * L) * s) * (48 / (s : ℝ) * (L * T (axis s))) := by
      unfold ε; gcongr
    _ = _ := by field_simp; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis
end
