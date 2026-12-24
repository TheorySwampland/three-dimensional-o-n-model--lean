module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Frequency
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The curvature per site of the constant rotation in a field is asymptotically at
least the stiffness in that field. The lowest frequency carries the second
moment of the transverse kernel, and the current correlations decay fast
enough to pass to zero frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open LeeYang PhaseDiagram Filter
open FixedCenter.Large (prismMap)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h : ℝ} {L M : ℕ} [NeZero L] [NeZero M]


theorem evenWave_one : evenWave (1 : ZMod L) = Real.cos (lowest L) := by
  have h1 := (wave_int (L := L) 1).1
  rwa [Int.cast_one, Int.cast_one, mul_one] at h1

omit [NeZero L] in
theorem one_sub_evenWave (a : ZMod L) :
    0 ≤ 1 - evenWave a ∧ 1 - evenWave a ≤ (lowest L)^2 / 2 * (a.valMinAbs : ℝ)^2 := by
  refine ⟨sub_nonneg.mpr (Real.cos_le_one _), ?_⟩
  have h1 := Real.one_sub_sq_div_two_le_cos (x := lowest L * a.valMinAbs)
  rw [evenWave]
  linarith only [h1, mul_pow (lowest L) (a.valMinAbs : ℝ) 2]

theorem sum_torusKernel_le (hij : i ≠ j) (hh : 0 < h) :
    ∑ z : ZMod L × Plate M, torusKernel (N := N) i j β h (prismMap L M) z ≤ 1 / h := by
  have h1 := kernel_row_le_one (N := N) (u := Prod.fst)
    (v := FixedCenter.Large.target (prismMap L M)) (J := fun _ => β) (h := fun _ => h) hij 0
  rw [← Finset.mul_sum] at h1
  rw [le_div_iff₀ hh, mul_comm]
  exact h1

omit [NeZero L] in
theorem square_step (a : ZMod L) : ((a+1).valMinAbs : ℝ)^2 ≤ 2 * (a.valMinAbs : ℝ)^2 + 2 ∧
    (a.valMinAbs : ℝ)^2 ≤ 2 * ((a+1).valMinAbs : ℝ)^2 + 2 := by
  have h1 := abs_le.mp (abs_step a)
  rw [← sq_abs (a.valMinAbs : ℝ), ← sq_abs ((a+1).valMinAbs : ℝ)]
  have h2 := abs_nonneg (a.valMinAbs : ℝ)
  have h3 := abs_nonneg ((a+1).valMinAbs : ℝ)
  constructor
  · nlinarith only [h1.1, h1.2, h2, h3, sq_nonneg (|(a.valMinAbs : ℝ)| - 1)]
  · nlinarith only [h1.1, h1.2, h2, h3, sq_nonneg (|((a+1).valMinAbs : ℝ)| - 1)]

/-- The currents change by little between frequency zero and the lowest frequency. -/
theorem current_gap (hij : i ≠ j) (hβ : 0 ≤ β) (hh : 0 < h) :
    ∑ z : ZMod L × Plate M, (1 - evenWave z.1) * currentMean (N := N) i j β h L M z ≤
      (lowest L)^2 / 2 * (6 * timeMoment (N := N) i j β h L M + 4 / h) := by
  let Q := torusKernel (N := N) i j β h (prismMap L M)
  have hQ : ∀ z, 0 ≤ Q z := torusKernel_nonneg hij hβ
  have h1 (z : ZMod L × Plate M) : (1 - evenWave z.1) * currentMean (N := N) i j β h L M z ≤
      (lowest L)^2 / 2 * ((z.1.valMinAbs : ℝ)^2 * (2 * Q z + Q (z + (1,0)) + Q (z - (1,0)))) := by
    obtain ⟨h2, h3⟩ := one_sub_evenWave z.1
    have h4 := (le_abs_self _).trans (abs_currentMean_le (N := N) (h := h) hij hβ z)
    have h5 : 0 ≤ 2 * Q z + Q (z + (1,0)) + Q (z - (1,0)) := by
      linarith only [hQ z, hQ (z + (1,0)), hQ (z - (1,0))]
    refine (mul_le_mul_of_nonneg_left h4 h2).trans ((mul_le_mul_of_nonneg_right h3 h5).trans_eq ?_)
    ring
  have e1 : ∑ z : ZMod L × Plate M, (z.1.valMinAbs : ℝ)^2 * Q (z + (1,0)) ≤
      ∑ z : ZMod L × Plate M, (2 * (z.1.valMinAbs : ℝ)^2 + 2) * Q z := by
    rw [← Equiv.sum_comp (Equiv.addRight ((1,0) : ZMod L × Plate M))
      fun z => (2 * (z.1.valMinAbs : ℝ)^2 + 2) * Q z]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (square_step z.1).2 (hQ _)
  have e2 : ∑ z : ZMod L × Plate M, (z.1.valMinAbs : ℝ)^2 * Q (z - (1,0)) ≤
      ∑ z : ZMod L × Plate M, (2 * (z.1.valMinAbs : ℝ)^2 + 2) * Q z := by
    rw [← Equiv.sum_comp (Equiv.addRight ((1,0) : ZMod L × Plate M))
      fun z => (z.1.valMinAbs : ℝ)^2 * Q (z - (1,0))]
    refine Finset.sum_le_sum fun z _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, Prod.fst_add]
    exact mul_le_mul_of_nonneg_right (square_step z.1).1 (hQ _)
  have e3 : ∑ z : ZMod L × Plate M, (2 * (z.1.valMinAbs : ℝ)^2 + 2) * Q z =
      2 * timeMoment (N := N) i j β h L M + 2 * ∑ z, Q z := by
    rw [timeMoment, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have e4 : ∑ z : ZMod L × Plate M, (z.1.valMinAbs : ℝ)^2 * (2 * Q z + Q (z + (1,0)) + Q (z - (1,0))) =
      2 * timeMoment (N := N) i j β h L M + ∑ z : ZMod L × Plate M, (z.1.valMinAbs : ℝ)^2 * Q (z + (1,0)) +
        ∑ z : ZMod L × Plate M, (z.1.valMinAbs : ℝ)^2 * Q (z - (1,0)) := by
    rw [timeMoment, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [← Finset.mul_sum, e4]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h6 := sum_torusKernel_le (N := N) (i := i) (j := j) (β := β) (L := L) (M := M) hij hh
  have h7 : 4 / h = 4 * (1 / h) := by ring
  rw [h7]
  linarith only [e1, e2, e3, h6]

/-- The curvature per site from below by the kernel in a box. -/
theorem fieldCurvature_ge (hij : i ≠ j) (hβ : 0 ≤ β) (hh : 0 < h) (hL : 2 ≤ L) {R : ℕ}
    (hR : lowest L * R ≤ 1) (hp : Set.InjOn (prismMap L M) (box R : Set Site)) :
    h^2 * ∑ x ∈ box R, ((x 0 : ℝ)^2 / 2 - (lowest L)^2 * (x 0 : ℝ)^4) *
        torusKernel (N := N) i j β h (prismMap L M) (prismMap L M x) -
      β^2 * ((lowest L)^2 / 2 * (6 * timeMoment (N := N) i j β h L M + 4 / h)) ≤
        fieldCurvature (N := N) β i j h L M / (L * (M:ℝ)^2) := by
  classical
  let k := lowest L
  let Q := torusKernel (N := N) i j β h (prismMap L M)
  have hQ : ∀ z, 0 ≤ Q z := torusKernel_nonneg hij hβ
  have hL0 : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hT : (0:ℝ) < L * (M:ℝ)^2 := mul_pos hL0 (pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) 2)
  have hk : 0 < k := div_pos (mul_pos two_pos Real.pi_pos) hL0
  have hkpi : k ≤ Real.pi := by
    rw [show k = 2 * Real.pi / L from rfl, div_le_iff₀ hL0, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hL) Real.pi_pos.le
  have hq0 : 0 < 1 - Real.cos k := by
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hkpi hk
    rw [Real.cos_zero] at h1
    exact sub_pos.mpr h1
  have hq1 : 1 - Real.cos k ≤ k^2 / 2 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := k)
    linarith only [h1]
  have hw := wave_curvature (N := N) (i := i) (j := j) (β := β) (h := h) (L := L) (M := M) hij
  rw [evenWave_one] at hw
  let W := ∑ z : ZMod L × Plate M, (1 - evenWave z.1) * Q z
  let X := β * contactMean (N := N) i j β h L M -
    β^2 * ∑ z : ZMod L × Plate M, evenWave z.1 * currentMean i j β h L M z
  have hX : 2 * (1 - Real.cos k) * X = h^2 * W := hw
  have hW : 0 ≤ W := Finset.sum_nonneg fun z _ => mul_nonneg (one_sub_evenWave z.1).1 (hQ z)
  have hX0 : 0 ≤ X := by
    refine nonneg_of_mul_nonneg_right (a := 2 * (1 - Real.cos k)) ?_ (by positivity)
    rw [hX]
    positivity
  have hXk : h^2 * W ≤ k^2 * X := by
    rw [← hX]
    refine mul_le_mul_of_nonneg_right ?_ hX0
    linarith only [hq1]
  have hbox : k^2 * ∑ x ∈ box R, ((x 0 : ℝ)^2 / 2 - k^2 * (x 0 : ℝ)^4) * Q (prismMap L M x) ≤ W := by
    have h1 (x : Site) (hx : x ∈ box R) : k^2 * (((x 0 : ℝ)^2 / 2 - k^2 * (x 0 : ℝ)^4) *
        Q (prismMap L M x)) ≤ (1 - evenWave (prismMap L M x).1) * Q (prismMap L M x) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hQ _)
      have h2 : evenWave (prismMap L M x).1 = Real.cos (k * x 0) := (wave_int (L := L) (x 0)).1
      have h3 : |k * (x 0 : ℝ)| ≤ 1 := by
        have h4 := (Pressure.box_mem_iff x R).mp hx 0
        have h5 : |(x 0 : ℝ)| ≤ R := by
          rw [abs_le]
          exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
        rw [abs_mul, abs_of_pos hk]
        exact (mul_le_mul_of_nonneg_left h5 hk.le).trans hR
      have h4 := (abs_le.mp (Real.cos_bound h3)).2
      have h5 : |k * (x 0 : ℝ)|^4 = k^4 * (x 0 : ℝ)^4 := by
        rw [← abs_pow, abs_of_nonneg (by positivity), mul_pow]
      rw [h5] at h4
      rw [h2]
      have h6 : 0 ≤ k^4 * (x 0 : ℝ)^4 := by positivity
      nlinarith only [h4, h6]
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_image (f := fun z : ZMod L × Plate M => (1 - evenWave z.1) * Q z) hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => mul_nonneg (one_sub_evenWave z.1).1 (hQ z)
  have hmain : h^2 * ∑ x ∈ box R, ((x 0 : ℝ)^2 / 2 - k^2 * (x 0 : ℝ)^4) * Q (prismMap L M x) ≤ X := by
    refine le_of_mul_le_mul_left (a := k^2) ?_ (pow_pos hk 2)
    have h1 := mul_le_mul_of_nonneg_left hbox (sq_nonneg h)
    linarith only [h1, hXk]
  have hgap := mul_le_mul_of_nonneg_left (current_gap (N := N) (i := i) (j := j) (β := β) (L := L)
    (M := M) hij hβ hh) (sq_nonneg β)
  have hV : fieldCurvature (N := N) β i j h L M / (L * (M:ℝ)^2) =
      X - β^2 * ∑ z : ZMod L × Plate M, (1 - evenWave z.1) * currentMean i j β h L M z := by
    rw [fieldCurvature_eq, mul_div_cancel_left₀ _ hT.ne']
    simp only [X, sub_mul, one_mul, Finset.sum_sub_distrib]
    ring
  rw [hV]
  linarith only [hmain, hgap]

/-- The curvature per site reaches the stiffness in the field. -/
theorem eventually_fieldCurvature_ge (h2 : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (κ : ℕ → ℕ) (hκ : ∀ r, r ≤ κ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, fieldStiffness β i j h - ε ≤
      fieldCurvature (N := N) β i j h (FixedCenter.Large.side (κ r)) (FixedCenter.Large.side r) /
        ((FixedCenter.Large.side (κ r) : ℝ) * (FixedCenter.Large.side r : ℝ)^2) := by
  classical
  obtain ⟨hK, hS⟩ := fieldKernel_moment h2 hij hβ hh
  let A₀ := ∑' x : Site, (x 0 : ℝ)^2 * fieldKernel β i j h x
  let δ := ε / 2 / (h^2 / 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨F, hF⟩ := (hS.hasSum.eventually (lt_mem_nhds (sub_lt_self A₀ hδ))).exists
  obtain ⟨R, hR⟩ := (eventually_subset_box F).exists
  have hsum : A₀ - δ < ∑ x ∈ box R, (x 0 : ℝ)^2 * fieldKernel β i j h x :=
    hF.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hR
      fun x _ _ => mul_nonneg (sq_nonneg _) (hK x))
  let c := prismCovering κ hκ
  let k (r : ℕ) := lowest (FixedCenter.Large.side (κ r))
  have hside : Tendsto (fun r => FixedCenter.Large.side (κ r)) atTop atTop :=
    FixedCenter.Large.tendsto_side.comp (tendsto_atTop_mono hκ tendsto_id)
  have hk : Tendsto k atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hside))
  let B := 2 / h^2 * (fieldStiffness β i j h + 1)
  have h1 : Tendsto (fun r => h^2 * ∑ x ∈ box R, ((x 0 : ℝ)^2 / 2 - (k r)^2 * (x 0 : ℝ)^4) *
      torusKernel (N := N) i j β h (c.map r) (c.map r x) -
        β^2 * ((k r)^2 / 2 * (6 * B + 4 / h))) atTop
      (𝓝 (h^2 * ∑ x ∈ box R, ((x 0 : ℝ)^2 / 2 - 0^2 * (x 0 : ℝ)^4) * fieldKernel β i j h x -
        β^2 * (0^2 / 2 * (6 * B + 4 / h)))) := by
    refine Tendsto.sub (Tendsto.const_mul _ (tendsto_finsetSum _ fun x _ => ?_)) ?_
    · exact (tendsto_const_nhds.sub ((hk.pow 2).mul_const _)).mul
        (tendsto_torusKernel (i := i) (j := j) h2 hβ hh c x)
    · exact (((hk.pow 2).div_const 2).mul_const _).const_mul _
  have h3 : fieldStiffness β i j h - ε <
      h^2 * ∑ x ∈ box R, ((x 0 : ℝ)^2 / 2 - 0^2 * (x 0 : ℝ)^4) * fieldKernel β i j h x -
        β^2 * (0^2 / 2 * (6 * B + 4 / h)) := by
    have h4 : h^2 * ∑ x ∈ box R, ((x 0 : ℝ)^2 / 2 - 0^2 * (x 0 : ℝ)^4) * fieldKernel β i j h x =
        h^2 / 2 * ∑ x ∈ box R, (x 0 : ℝ)^2 * fieldKernel β i j h x := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have h5 := mul_lt_mul_of_pos_left hsum (show 0 < h^2 / 2 by positivity)
    have h6 : h^2 / 2 * δ = ε / 2 := by
      simp only [δ]
      field_simp
    rw [h4, fieldStiffness]
    change h^2 / 2 * A₀ - ε < _
    rw [mul_sub, h6] at h5
    linarith only [h5, hε]
  have hinj := ExternalField.covering_injOn c (box R)
  have hkR : ∀ᶠ r in atTop, k r * R ≤ 1 := by
    have h4 := (hk.mul_const (R:ℝ)).eventually (gt_mem_nhds (show 0 * (R:ℝ) < 1 by norm_num))
    exact h4.mono fun r hr => hr.le
  filter_upwards [h1.eventually (lt_mem_nhds h3), hinj, hkR, hside.eventually_ge_atTop 2,
    eventually_timeMoment_le (N := N) (i := i) (j := j) h2 hij hβ hh κ hκ one_pos]
      with r hr hi hkr hL hm
  refine hr.le.trans (le_trans ?_ (fieldCurvature_ge (N := N) (i := i) (j := j)
    (L := FixedCenter.Large.side (κ r)) (M := FixedCenter.Large.side r) hij hβ.le hh hL hkr hi))
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (sq_nonneg β)) _
  have h4 : timeMoment (N := N) i j β h (FixedCenter.Large.side (κ r)) (FixedCenter.Large.side r) ≤ B := by
    have h5 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 / h^2 by positivity)
    refine le_of_eq_of_le ?_ h5
    field_simp
  linarith only [h4]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
