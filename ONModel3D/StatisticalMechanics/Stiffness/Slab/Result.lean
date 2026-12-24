module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Limit
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The bulk pressure increase of a small imaginary rotation at zero field is
bounded by the stiffness in a homogeneous field of larger strength,
uniform-phase-diagram/ordering/slab.md, equation (1), for three and four
components. No assumption is made on the spontaneous magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open Filter
open FixedCenter.Large (bulkRate rate prismGain HasRate RateBounded dvd_side)
open FixedCenter.Large.Charge (hasRate rateBounded)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ}


/-- The infimum over all angles of the normalized bulk pressure increase at zero field. -/
def restStiffness (β : ℝ) (i j : Fin N) : ℝ := ⨅ t : Set.Ioc (0:ℝ) 1, bulkRate β i j t

theorem restStiffness_nonneg (hβ : 0 ≤ β) (hij : i ≠ j) : 0 ≤ restStiffness β i j :=
  Real.iInf_nonneg fun t => (rateBounded hβ hij).bulk_nonneg t.2.1 t.2.2

theorem restStiffness_le (hβ : 0 ≤ β) (hij : i ≠ j) (ht : 0 < t) (ht1 : t ≤ 1) :
    restStiffness β i j ≤ bulkRate β i j t :=
  ciInf_le ⟨0, by
    rintro _ ⟨t, rfl⟩
    exact (rateBounded hβ hij).bulk_nonneg t.2.1 t.2.2⟩ (⟨t, ht, ht1⟩ : Set.Ioc (0:ℝ) 1)

/-- The bound at a finite distance `n + 1` of the cutting planes. -/
theorem bulkRate_le_planes (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (hh1 : h ≤ 1) {n : ℕ} (hn : 1 ≤ n) (ht : 0 < t) (ht1 : t * ((n:ℝ) + 1) < 1/2) :
    bulkRate β i j t ≤ fieldStiffness β i j h + (4 * momentBound β / (h * ((n:ℝ) + 1)) +
      128 * β * t^2 * ((n:ℝ) + 1)^2) := by
  have h2 : 2 ≤ N.val := by omega
  have ht2 : t ≤ 1 := by
    have h5 : t * 1 ≤ t * ((n:ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg n)) ht.le
    linarith only [h5, ht1]
  have hb := rateBounded hβ.le hij
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have hex (r : ℕ) : ∃ m, r ≤ m ∧ 2 * (n+1) ∣ FixedCenter.Large.side m ∧
      rate β i j (FixedCenter.Large.side r) t ≤
        prismGain β i j (FixedCenter.Large.side m) (FixedCenter.Large.side r) t + ε / 2 := by
    have h5 := ((hasRate hβ.le hij).side (FixedCenter.Large.side r) ht ht2).eventually
      (lt_mem_nhds (sub_lt_self _ hε2))
    obtain ⟨m, hm, hd, hr⟩ := (h5.and ((dvd_side (Nat.succ_pos n)).and (eventually_ge_atTop r))).exists
    exact ⟨m, hr, hd, by linarith only [hm]⟩
  choose κ hκ hd hr using hex
  refine limsup_le_of_le (hb.isCobounded ht ht2) ?_
  filter_upwards [eventually_timeMoment_le (N := N) (i := i) (j := j) h2 hij hβ hh κ hκ hε2] with r hm
  refine (hr r).trans ?_
  obtain ⟨c, hc⟩ := hd r
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact NeZero.ne (FixedCenter.Large.side (κ r)) (by rw [hc, mul_zero])
  have hg : ∀ (L : ℕ) [NeZero L], L = 2 * c * (n+1) →
      prismGain (N := N) β i j L (FixedCenter.Large.side r) t ≤
        h^2 / 2 * timeMoment (N := N) i j β h L (FixedCenter.Large.side r) +
          4 * momentBound β / (h * ((n:ℝ) + 1)) + 128 * β * t^2 * ((n:ℝ) + 1)^2 := by
    intro L hL he
    subst he
    exact prismGain_le h3 h4 hij hβ hh hh1 hn (by omega) ht ht1
  have h5 := hg (FixedCenter.Large.side (κ r)) (by rw [hc]; ring)
  linarith only [h5, hm]

/-- The bulk stiffness from above by the stiffness in a field of strength at least the angle. -/
theorem exists_slab_bound (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ t h : ℝ, 0 < t → t ≤ h → h ≤ 1 →
      restStiffness β i j ≤ bulkRate β i j t ∧
        bulkRate β i j t ≤ fieldStiffness β i j h + C * (t / h) ^ (2/3 : ℝ) := by
  have hmb : 0 < momentBound β := by
    unfold momentBound
    positivity
  refine ⟨4 * momentBound β + 512 * β, by positivity, fun t h ht hth hh1 => ?_⟩
  have hh : 0 < h := ht.trans_le hth
  refine ⟨restStiffness_le hβ.le hij ht (hth.trans hh1), ?_⟩
  let x := (t / h) ^ (1/3 : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos (div_pos ht hh) _
  have hx3 : x^3 = t / h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ht hh).le]
    norm_num
  have hx2 : (t / h) ^ (2/3 : ℝ) = x^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ht hh).le]
    norm_num
  rw [hx2]
  have hF := fieldStiffness_nonneg (N := N) (i := i) (j := j) (by omega) hij hβ hh
  by_cases hs : x ≤ 1/8
  · have hte : t = h * x^3 := by
      rw [hx3]
      field_simp
    let m := ⌈x / t⌉₊
    have hq : 64 ≤ x / t := by
      rw [le_div_iff₀ ht, hte]
      have h5 : x^2 ≤ 1/64 := by nlinarith only [hs, hx]
      have h6 : h * x^3 ≤ x^3 := mul_le_of_le_one_left (by positivity) hh1
      nlinarith only [h5, h6, hx]
    have hm1 : x / t ≤ m := Nat.le_ceil _
    have hm2 : (m:ℝ) ≤ 2 * (x / t) := by
      have h5 := (Nat.ceil_lt_add_one (show 0 ≤ x / t by positivity)).le
      linarith only [h5, hq]
    have hm64 : (64:ℝ) ≤ m := hq.trans hm1
    have hm64' : 64 ≤ m := by exact_mod_cast hm64
    have hm0 : (0:ℝ) < m := by linarith only [hm64]
    have hmn : (((m - 1 : ℕ) : ℝ) + 1) = m := by
      exact_mod_cast (by omega : m - 1 + 1 = m)
    have htm : t * m ≤ 2 * x := by
      refine (mul_le_mul_of_nonneg_left hm2 ht.le).trans_eq ?_
      field_simp
    have h5 := bulkRate_le_planes (N := N) (i := i) (j := j) (n := m - 1) h3 h4 hij hβ hh hh1
      (by omega) ht (by rw [hmn]; linarith only [htm, hs])
    rw [hmn] at h5
    have h6 : 4 * momentBound β / (h * m) ≤ 4 * momentBound β * x^2 := by
      rw [div_le_iff₀ (mul_pos hh hm0)]
      have h7 : 1 ≤ x^2 * (h * m) := by
        have h8 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ x^2 * h by positivity)
        have h9 : x^2 * h * (x / t) = 1 := by
          rw [hte]
          field_simp
        rw [h9] at h8
        linarith only [h8]
      have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 4 * momentBound β by positivity)
      linarith only [h8]
    have h7 : 128 * β * t^2 * (m:ℝ)^2 ≤ 512 * β * x^2 := by
      have h8 : (t * m)^2 ≤ (2 * x)^2 := pow_le_pow_left₀ (by positivity) htm 2
      have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 128 * β by positivity)
      linarith only [h9]
    linarith only [h5, h6, h7]
  · have hs' : 1/8 < x := not_le.mp hs
    have h5 := (rateBounded hβ.le hij).bulk_le ht (hth.trans hh1)
    have h6 : 1/64 ≤ x^2 := by nlinarith only [hs']
    have h7 : 2 * β ≤ 512 * β * x^2 := by
      have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 512 * β by positivity)
      linarith only [h8, hβ]
    have h8 : 0 ≤ 4 * momentBound β * x^2 := by positivity
    linarith only [h5, h7, h8, hF]

/-- The bulk stiffness at zero field is at most the stiffness in every field. -/
theorem restStiffness_le_field (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hβ : 0 < β)
    (hh : 0 < h) (hh1 : h ≤ 1) : restStiffness β i j ≤ fieldStiffness β i j h := by
  obtain ⟨C, hC, hb⟩ := exists_slab_bound h3 h4 hij hβ
  have hl : Tendsto (fun t : ℝ => fieldStiffness β i j h + C * (t / h) ^ (2/3 : ℝ)) (𝓝[>] 0)
      (𝓝 (fieldStiffness β i j h)) := by
    have h5 : Tendsto (fun t : ℝ => (t / h) ^ (2/3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h6 : Continuous fun t : ℝ => (t / h) ^ (2/3 : ℝ) :=
        (continuous_id.div_const h).rpow_const fun _ => .inr (by norm_num)
      have h7 := (h6.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h7
    simpa using (h5.const_mul C).const_add (fieldStiffness β i j h)
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioc_mem_nhdsGT hh] with t ht
  exact (hb t h ht.1 ht.2 hh1).1.trans (hb t h ht.1 ht.2 hh1).2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
