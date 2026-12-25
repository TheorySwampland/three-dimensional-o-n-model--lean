module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Envelope

/-! The even moments of a centred Lipschitz reading of finitely many amplitudes,
positive/distant.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {J : Type} [Fintype J] {z : J → Site} {f : (J → ℝ) → ℝ} {a : J → ℝ} {m : ℕ}

/-- The nearest point of the unit cube. -/
def project (u : J → ℝ) (l : J) : ℝ := max 0 (min 1 (u l))

omit [Fintype J] in
theorem project_mem (u : J → ℝ) : project u ∈ Set.Icc (0 : J → ℝ) 1 :=
  ⟨fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩

omit [Fintype J] in
theorem project_eq {u : J → ℝ} (hu : u ∈ Set.Icc (0 : J → ℝ) 1) : project u = u := funext fun l => by
  have h0 : 0 ≤ u l := hu.1 l
  have h1 : u l ≤ 1 := hu.2 l
  rw [project, min_eq_right h1, max_eq_right h0]

omit [Fintype J] in
@[fun_prop] theorem continuous_project : Continuous (project (J := J)) :=
  continuous_pi fun l => continuous_const.max (continuous_const.min (continuous_apply l))

/-- A reading with Lipschitz constants is continuous on the cube. -/
theorem continuous_reading (hf : ∀ u ∈ Set.Icc (0 : J → ℝ) 1, ∀ w ∈ Set.Icc (0 : J → ℝ) 1,
    |f u - f w| ≤ ∑ l, a l * |u l - w l|) : Continuous fun u => f (project u) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hc : Continuous fun u : J → ℝ => ∑ l, a l * |project u l - project w l| := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun u => ?_)
    ((hc.tendsto w).trans_eq (congrArg nhds (by simp)))
  rw [Real.dist_eq]
  exact hf _ (project_mem u) _ (project_mem w)

/-- Two copies compare the differences of two increasing functions with their sums. -/
theorem copy_compare (h : Setting β ν i j) {F G : (J → ℝ) → ℝ} (cF : Continuous F)
    (cG : Continuous G) (mF : MonotoneOn F (Set.Icc 0 1)) (mG : MonotoneOn G (Set.Icc 0 1)) :
    ∫ p : SpinConfiguration N × SpinConfiguration N,
      ((F (lengths i j z p.2) - F (lengths i j z p.1)) -
        (G (lengths i j z p.2) - G (lengths i j z p.1))) ^ (2 * m)
          ∂(ν.toMeasure.prod ν.toMeasure) ≤
    ∫ p : SpinConfiguration N × SpinConfiguration N,
      ((F (lengths i j z p.2) - F (lengths i j z p.1)) +
        (G (lengths i j z p.2) - G (lengths i j z p.1))) ^ (2 * m)
          ∂(ν.toMeasure.prod ν.toMeasure) := by
  let x (p : SpinConfiguration N × SpinConfiguration N) := F (lengths i j z p.2) - F (lengths i j z p.1)
  let y (p : SpinConfiguration N × SpinConfiguration N) := G (lengths i j z p.2) - G (lengths i j z p.1)
  have cx : Continuous x := by unfold x; fun_prop
  have cy : Continuous y := by unfold y; fun_prop
  have hi {H : SpinConfiguration N × SpinConfiguration N → ℝ} (hH : Continuous H) :
      Integrable H (ν.toMeasure.prod ν.toMeasure) :=
    hH.integrable_of_hasCompactSupport (.of_compactSpace _)
  let c (k : ℕ) : ℝ := ((2 * m).choose k : ℝ) * (1 - (-1) ^ (2 * m - k))
  have hc (k : ℕ) : 0 ≤ c k := by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    rcases neg_one_pow_eq_or ℝ (2 * m - k) with h1 | h1 <;> rw [h1] <;> norm_num
  have e (p : SpinConfiguration N × SpinConfiguration N) : (x p + y p) ^ (2 * m) - (x p - y p) ^ (2 * m) =
      ∑ k ∈ Finset.range (2 * m + 1), c k * (x p ^ k * y p ^ (2 * m - k)) := by
    rw [sub_eq_add_neg (x p), add_pow, add_pow, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (y p)]
    unfold c
    ring
  have h1 : 0 ≤ ∫ p, ((x p + y p) ^ (2 * m) - (x p - y p) ^ (2 * m)) ∂(ν.toMeasure.prod ν.toMeasure) := by
    simp only [e]
    rw [integral_finsetSum _ fun k _ => hi (by fun_prop)]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [integral_const_mul]
    refine mul_nonneg (hc k) ?_
    have hk' : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [integral_prod _ (hi (by fun_prop))]
    exact copy_nonneg (z := z) h cF cG mF mG (by rw [Nat.add_sub_cancel' hk']; exact even_two_mul m)
  rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop))] at h1
  exact sub_nonneg.mp h1

/-- The even moments of a centred reading. -/
theorem reading_moment (h : Setting β ν i j)
    (hf : ∀ u ∈ Set.Icc (0 : J → ℝ) 1, ∀ w ∈ Set.Icc (0 : J → ℝ) 1,
      |f u - f w| ≤ ∑ l, a l * |u l - w l|)
    (h0 : ∫ σ, f (lengths i j z σ) ∂ν.toMeasure = 0) (m : ℕ) :
    ∫ σ, f (lengths i j z σ) ^ (2 * m) ∂ν.toMeasure ≤
      2 ^ (2 * m) * ∫ σ, (∑ l, a l * amp i j (z l) σ) ^ (2 * m) ∂ν.toMeasure := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let k (u : J → ℝ) : ℝ := f (project u)
  let g (u : J → ℝ) : ℝ := ∑ l, a l * u l
  have ck : Continuous k := continuous_reading hf
  have cg : Continuous g := by unfold g; fun_prop
  have hk (σ : SpinConfiguration N) : k (lengths i j z σ) = f (lengths i j z σ) := by
    change f (project _) = _
    rw [project_eq (lengths_mem h.ne σ)]
  have hd {u w : J → ℝ} (hu : u ∈ Set.Icc (0 : J → ℝ) 1) (hw : w ∈ Set.Icc (0 : J → ℝ) 1)
      (huw : u ≤ w) : |k u - k w| ≤ g w - g u := by
    change |f (project u) - f (project w)| ≤ _
    rw [project_eq hu, project_eq hw]
    refine (hf u hu w hw).trans (le_of_eq ?_)
    simp only [g, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (huw l))]
    ring
  have h1 := copy_compare (z := z) (m := m) h (F := fun u => g u + k u) (G := fun u => g u - k u)
    (cg.add ck) (cg.sub ck)
    (fun u hu w hw huw => by linarith [(abs_le.mp (hd hu hw huw)).2])
    (fun u hu w hw huw => by linarith [(abs_le.mp (hd hu hw huw)).1])
  have hi {H : SpinConfiguration N × SpinConfiguration N → ℝ} (hH : Continuous H) :
      Integrable H (ν.toMeasure.prod ν.toMeasure) :=
    hH.integrable_of_hasCompactSupport (.of_compactSpace _)
  let D (σ : SpinConfiguration N) : ℝ := ∑ l, a l * amp i j (z l) σ
  have hD (σ τ : SpinConfiguration N) : g (lengths i j z σ) - g (lengths i j z τ) = D σ - D τ := by
    simp only [g, D, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [lengths, amp]; ring
  have cD : Continuous D := by
    refine continuous_finsetSum _ fun l _ => continuous_const.mul ?_
    exact (((continuous_component (z l) i).pow 2).add ((continuous_component (z l) j).pow 2)).sub
      continuous_const
  have e1 (p : SpinConfiguration N × SpinConfiguration N) :
      ((g (lengths i j z p.2) + k (lengths i j z p.2) - (g (lengths i j z p.1) + k (lengths i j z p.1))) -
        (g (lengths i j z p.2) - k (lengths i j z p.2) - (g (lengths i j z p.1) - k (lengths i j z p.1)))) =
          2 * (k (lengths i j z p.2) - k (lengths i j z p.1)) := by ring
  have e2 (p : SpinConfiguration N × SpinConfiguration N) :
      ((g (lengths i j z p.2) + k (lengths i j z p.2) - (g (lengths i j z p.1) + k (lengths i j z p.1))) +
        (g (lengths i j z p.2) - k (lengths i j z p.2) - (g (lengths i j z p.1) - k (lengths i j z p.1)))) =
          2 * (D p.2 - D p.1) := by rw [← hD]; ring
  simp only [e1, e2, mul_pow] at h1
  rw [integral_const_mul, integral_const_mul] at h1
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  have hev : Even (2 * m) := even_two_mul m
  have h3 : ∫ σ, f (lengths i j z σ) ^ (2 * m) ∂ν.toMeasure ≤
      ∫ p : SpinConfiguration N × SpinConfiguration N,
        (k (lengths i j z p.2) - k (lengths i j z p.1)) ^ (2 * m) ∂(ν.toMeasure.prod ν.toMeasure) := by
    rw [integral_prod _ (hi (by fun_prop))]
    refine integral_mono (integrable ν ?_) (integrable ν ?_) fun τ => ?_
    · simp only [← hk]
      fun_prop
    · simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
        (μ := ν.toMeasure)
        (f := fun τ σ => (k (lengths i j z σ) - k (lengths i j z τ)) ^ (2 * m))
        (by fun_prop) isCompact_univ
    · have h4 := hev.convexOn_pow.map_integral_le (μ := ν.toMeasure)
        (f := fun σ => k (lengths i j z σ) - k (lengths i j z τ)) (by fun_prop) isClosed_univ
        (.of_forall fun _ => Set.mem_univ _) (integrable ν (by fun_prop)) (integrable ν (by fun_prop))
      have h5 : ∫ σ, (k (lengths i j z σ) - k (lengths i j z τ)) ∂ν.toMeasure =
          -f (lengths i j z τ) := by
        rw [integral_sub (integrable ν (by fun_prop)) (integrable ν continuous_const), integral_const,
          probReal_univ, one_smul, hk]
        simp only [hk, h0, zero_sub]
      rw [h5, hev.neg_pow] at h4
      exact h4
  have h6 : ∫ p : SpinConfiguration N × SpinConfiguration N, (D p.2 - D p.1) ^ (2 * m)
      ∂(ν.toMeasure.prod ν.toMeasure) ≤ 2 ^ (2 * m) * ∫ σ, D σ ^ (2 * m) ∂ν.toMeasure := by
    have h7 (p : SpinConfiguration N × SpinConfiguration N) : (D p.2 - D p.1) ^ (2 * m) ≤
        2 ^ (2 * m - 1) * (D p.2 ^ (2 * m) + D p.1 ^ (2 * m)) := by
      rw [← hev.pow_abs, ← hev.pow_abs (D p.2), ← hev.pow_abs (D p.1)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) _).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) _)
    refine (integral_mono (hi (by fun_prop)) (hi (by fun_prop)) h7).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_prod _ (hi (by fun_prop)), integral_prod _ (hi (by fun_prop))]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← two_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
  exact h3.trans (h2.trans h6)

/-- The growth of the even moments of a centred reading of the sites of a finite set. -/
theorem reading_growth (h : Setting β ν i j) {S : Finset Site} {f : (↥S → ℝ) → ℝ} {v : Site → ℝ}
    (hv : ∀ x, 0 ≤ v x) (hf : ∀ u ∈ Set.Icc (0 : ↥S → ℝ) 1, ∀ w ∈ Set.Icc (0 : ↥S → ℝ) 1,
      |f u - f w| ≤ ∑ x : ↥S, v x * |u x - w x|)
    (h0 : ∫ σ, f (lengths i j (fun x : ↥S => x.val) σ) ∂ν.toMeasure = 0) (hm : 1 ≤ m) :
    ∫ σ, f (lengths i j (fun x : ↥S => x.val) σ) ^ (2 * m) ∂ν.toMeasure ≤
      (320 * (2 * m : ℕ) * √(ampForm ν S v i j)) ^ (2 * m) := by
  have h1 := reading_moment (a := fun x : ↥S => v x) h hf h0 m
  have h2 := amp_moment h S hv (p := 2 * m) (by omega)
  have e (σ : SpinConfiguration N) : (∑ x : ↥S, v x * amp i j x σ) ^ (2 * m) =
      |ampSum S v i j σ| ^ (2 * m) := by
    rw [(even_two_mul m).pow_abs, ampSum, Finset.sum_coe_sort S fun x => v x * amp i j x σ]
  simp only [e] at h1
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
