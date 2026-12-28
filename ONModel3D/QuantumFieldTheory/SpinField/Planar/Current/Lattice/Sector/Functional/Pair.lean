module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Face

/-!
# The two-spin function vanishes

It is odd in the normal separation, and positivity of the folded product
makes it nondecreasing in front of the mirror. At large normal separation it
approaches its value on the normal line, which is zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional

open Filter QFTInfra.Foundation
open scoped Topology

variable {E D : Word → ℝ} {g q : ℝ}

/-- The first component at the origin and the second at v. -/
def leg (D : Word → ℝ) (v : Point 2) : ℝ := D (spinAt 0 0 + spinAt 1 v)

theorem pair_separated {i j : Fin 2} {x y : Point 2} (h : x ≠ y) :
    Separated (spinAt i x + spinAt j y) := by
  refine separated_add.mpr ⟨separated_spinAt _ _, separated_spinAt _ _, ?_⟩
  intro a ha b hb
  rw [Multiset.mem_singleton.mp ha, Multiset.mem_singleton.mp hb]
  exact h

theorem leg_eq (h : Source E D g q) {x y : Point 2} (hxy : x ≠ y) :
    D (spinAt 0 x + spinAt 1 y) = leg D (y - x) := by
  have hs : Separated (spinAt 0 0 + spinAt 1 (y - x)) :=
    pair_separated (sub_ne_zero.mpr hxy.symm).symm
  have he := h.shift _ x hs
  rwa [shift_add_word, shift_spinAt, shift_spinAt, zero_add, sub_add_cancel] at he

/-- Prescribe the normal coordinate. -/
def at_depth (t : Point 2) (d : ℝ) : Point 2 := Function.update t 0 d

@[simp] theorem at_depth_zero (t : Point 2) (d : ℝ) : at_depth t d 0 = d := by simp [at_depth]

theorem at_depth_other (t : Point 2) (d : ℝ) {i : Fin 3} (hi : i ≠ 0) : at_depth t d i = t i := by
  simp [at_depth, Function.update_of_ne hi]

theorem at_depth_ne (t : Point 2) {d : ℝ} (hd : d ≠ 0) : at_depth t d ≠ 0 := by
  intro h
  exact hd (by simpa using congrFun h 0)

theorem mirror_at_depth (t : Point 2) (d : ℝ) : mirror (at_depth t d) = at_depth t (-d) := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp
  · rw [mirror_ne_coord _ hi, at_depth_other _ _ hi, at_depth_other _ _ hi]

theorem depth_sub (t : Point 2) (d e : ℝ) : at_depth t d - at_depth 0 e = at_depth t (d - e) := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp
  · simp [at_depth_other _ _ hi]

theorem leg_mirror (h : Source E D g q) {v : Point 2} (hv : v ≠ 0) :
    leg D (mirror v) = -leg D v := by
  have hm : Magnetic (spinAt 0 0 + spinAt 1 v) := (magnetic_spinAt _ _).add (magnetic_spinAt _ _)
  have hf := h.flip _ (pair_separated (i := 0) (j := 1) hv.symm)
  rwa [hm.sign, neg_one_mul, flip_add_word, flip_spinAt, flip_spinAt, mirror_fixed rfl] at hf

theorem leg_neg (h : Source E D g q) (t : Point 2) {d : ℝ} (hd : d ≠ 0) :
    leg D (at_depth t (-d)) = -leg D (at_depth t d) := by
  rw [← mirror_at_depth]
  exact leg_mirror h (at_depth_ne t hd)

theorem leg_axis (hE : Mean E) (h : Source E D g q) {d : ℝ} (hd : 0 < d) :
    leg D (at_depth 0 d) = 0 := by
  have hp : 0 < at_depth 0 (d / 2) 0 := by
    rw [at_depth_zero]
    exact half_pos hd
  have hf := face_zero hE h hp
  rw [leg_eq h (mirror_ne hp).symm, mirror_at_depth, depth_sub, sub_neg_eq_add, add_halves] at hf
  exact hf

/-- Monotonicity in front of the mirror. -/
theorem leg_mono (h : Source E D g q) (t : Point 2) {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    leg D (at_depth t c) ≤ leg D (at_depth t d) := by
  have hu : 0 < at_depth 0 ((c + d) / 2) 0 := by
    rw [at_depth_zero]
    linarith
  have hv : 0 < at_depth t ((d - c) / 2) 0 := by
    rw [at_depth_zero]
    linarith
  have hne {a b : ℝ} (hab : a ≠ b) (s s' : Point 2) : at_depth s a ≠ at_depth s' b := by
    intro he
    exact hab (by simpa using congrFun he 0)
  have hp := h.positive _ _ hu hv (hne (by linarith) _ _)
  unfold firstFold at hp
  simp only [add_zero, mirror_at_depth] at hp
  rw [leg_eq h (hne (by linarith) _ _), leg_eq h (hne (by linarith) _ _),
    leg_eq h (hne (by linarith) _ _), leg_eq h (hne (by linarith) _ _)] at hp
  simp only [depth_sub] at hp
  rw [show (d - c) / 2 - (c + d) / 2 = -c by ring, show -((d - c) / 2) - (c + d) / 2 = -d by ring,
    show (d - c) / 2 - -((c + d) / 2) = d by ring,
    show -((d - c) / 2) - -((c + d) / 2) = c by ring, leg_neg h t hc.ne',
    leg_neg h t (hc.trans hcd).ne'] at hp
  linarith only [hp]

theorem word_pair (i j : Fin 2) (x y : Point 2) :
    word (.inl ∘ ![i, j]) ![x, y] = spinAt i x + spinAt j y := by
  unfold word
  rw [Fin.univ_val_map]
  rfl

theorem leg_continuous (h : Source E D g q) {v : Point 2} (hv : v ≠ 0) :
    ContinuousAt (leg D) v := by
  have hi : Function.Injective ![(0 : Point 2), v] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hc : Continuous fun w : Point 2 => (![0, w] : Config 2 2) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hk := ((h.continuous 2 ![0, 1]).continuousAt
    ((Stress.Fixed.Construction.isOpen_injective_config 2).mem_nhds hi)).comp
      (f := fun w : Point 2 => (![0, w] : Config 2 2)) hc.continuousAt
  refine hk.congr (.of_forall fun w => ?_)
  exact congrArg D (word_pair 0 1 0 w)

theorem leg_nonneg (h : Source E D g q) (t : Point 2) (ht : at_depth t 0 ≠ 0) {d : ℝ}
    (hd : 0 < d) : 0 ≤ leg D (at_depth t d) := by
  have hzero : leg D (at_depth t 0) = 0 := by
    have hm := leg_mirror h ht
    rw [mirror_at_depth, neg_zero] at hm
    linarith only [hm]
  have hc : Continuous (at_depth t) := by
    unfold at_depth
    exact continuous_const.update 0 continuous_id
  have hl := ((leg_continuous h ht).comp (f := at_depth t) hc.continuousAt).tendsto
  simp only [Function.comp_apply, hzero] at hl
  refine le_of_tendsto (hl.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioo_mem_nhdsGT hd] with c hc
  exact leg_mono h t hc.1 hc.2

/-- Far in front of the mirror the tangential separation has no effect. -/
theorem leg_nonpos (hE : Mean E) (h : Source E D g q) (t : Point 2) {d : ℝ} (hd : 0 < d) :
    leg D (at_depth t d) ≤ 0 := by
  obtain ⟨C, d₀, hC, hd₀, hb⟩ := h.spin_difference
  have hq := h.spin_power
  let s := at_depth t 0
  have hlim : Tendsto (fun K : ℝ => C * max 1 ‖s‖ * K ^ (1 - q)) atTop (𝓝 0) := by
    have hn : Tendsto (fun K : ℝ => K ^ (1 - q)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (by linarith : 0 < q - 1)
    simpa only [mul_zero] using hn.const_mul (C * max 1 ‖s‖)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop d, eventually_ge_atTop d₀,
    eventually_ge_atTop (2 * ‖s‖)] with K h₁ h₂ h₃
  have hK : 0 < K := hd.trans h₁
  have hn : ‖at_depth 0 K‖ = K := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hK.le).mpr fun i => ?_) ?_
    · by_cases hi : i = 0
      · subst i
        rw [at_depth_zero, Real.norm_eq_abs, abs_of_pos hK]
      · rw [at_depth_other _ _ hi, Pi.zero_apply, norm_zero]
        exact hK.le
    · have hz := norm_le_pi_norm (at_depth 0 K) 0
      rw [at_depth_zero, Real.norm_eq_abs, abs_of_pos hK] at hz
      exact hz
  have hs : at_depth 0 K + s = at_depth t K := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [s]
    · simp [s, at_depth_other _ _ hi]
  have hh := hb 0 (at_depth 0 K) s K K h₂ (by rw [norm_zero]; exact hK.le) hn.le
    (by rw [dist_zero_left, hn]) h₃
  rw [hs] at hh
  change |leg D (at_depth t K) - leg D (at_depth 0 K)| ≤ _ at hh
  rw [leg_axis hE h hK, sub_zero] at hh
  refine (leg_mono h t hd h₁).trans ((le_abs_self _).trans (hh.trans_eq ?_))
  rw [sub_eq_add_neg, Real.rpow_add hK, Real.rpow_one]
  field_simp

theorem leg_zero (hE : Mean E) (h : Source E D g q) {v : Point 2} (hv : v ≠ 0) :
    leg D v = 0 := by
  have hself : v = at_depth v (v 0) := (Function.update_eq_self 0 v).symm
  have hfront (t : Point 2) {d : ℝ} (hd : 0 < d) : leg D (at_depth t d) = 0 := by
    refine le_antisymm (leg_nonpos hE h t hd) ?_
    by_cases ht : at_depth t 0 = 0
    · have he : at_depth t d = at_depth 0 d := by
        funext i
        by_cases hi : i = 0
        · subst i
          simp
        · have hz := congrFun ht i
          rw [at_depth_other _ _ hi] at hz
          rw [at_depth_other _ _ hi, at_depth_other _ _ hi, hz]
      rw [he, leg_axis hE h hd]
    · exact leg_nonneg h t ht hd
  rcases lt_trichotomy (v 0) 0 with hn | hz | hp
  · have he := leg_neg h v (d := -(v 0)) (by linarith)
    rw [neg_neg, ← hself, hfront v (by linarith), neg_zero] at he
    exact he
  · have hm := leg_mirror h hv
    rw [mirror_fixed hz] at hm
    linarith only [hm]
  · rw [hself]
    exact hfront v hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional
end
