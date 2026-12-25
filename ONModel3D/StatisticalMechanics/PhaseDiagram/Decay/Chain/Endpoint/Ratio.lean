module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Positive.Result

/-! The units at two radii. The coefficient has positive bounds at every large radius, so
the amplitude of the double label at the radius `t * R` is at most a constant times
`t⁻¹` times the amplitude at `R`, with a constant which does not depend on `t`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Growth (triple)
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem norm_point_axis {R : ℕ} (hR : 0 < R) (r : ℕ) : ‖point R (axis r)‖ = r / R := by
  have h : point R (axis r) = EuclideanSpace.single 0 ((r:ℝ) / R) := by
    ext l
    rw [Tensor.point_apply,axis]
    by_cases hl : l = 0
    · subst hl
      simp
    · simp [hl]
  rw [h,PiLp.norm_single,Real.norm_of_nonneg (by positivity)]

/-- The ordinary amplitude at a multiple of the radius. -/
theorem axial_ratio (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) {t : ℝ}
    (ht : 0 < t) : ∀ᶠ R : ℕ in atTop, ∀ d : ℕ, t / 2 * R ≤ d → (d:ℝ) ≤ t * R →
      axial i j ν d ≤ 3 / t * axial i j ν R ∧ axial i j ν R ≤ 2 * t * axial i j ν d := by
  filter_upwards [hf.newton (t / 2) t (1 / (2 * t)) (by positivity) (by positivity),
    eventually_gt_atTop 0] with R h1 hR d hd hd'
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hg := Growth.axial_pos h hij R
  have h2 := norm_point_axis hR d
  have h3 : t / 2 ≤ (d:ℝ) / R := (le_div_iff₀ hR').mpr hd
  have h4 : (d:ℝ) / R ≤ t := (div_le_iff₀ hR').mpr hd'
  have h5 := h1 (axis d) (h2 ▸ h3) (h2 ▸ h4)
  rw [h2] at h5
  obtain ⟨h6,h7⟩ := abs_le.mp h5
  have h8 : ((d:ℝ) / R)⁻¹ ≤ 2 / t := (inv_anti₀ (by positivity) h3).trans_eq (by field_simp)
  have h9 : 1 / t ≤ ((d:ℝ) / R)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by linarith) h4
  have h10 : 1 / t = 1 / (2 * t) + 1 / (2 * t) := by field_simp; norm_num
  have h11 : 2 / t = 1 / t + 1 / t := by ring
  have h12 : 3 / t = 1 / t + 1 / t + 1 / t := by ring
  change _ ≤ axial i j ν d / axial i j ν R - _ at h6
  change axial i j ν d / axial i j ν R - _ ≤ _ at h7
  constructor
  · rw [← div_le_iff₀ hg]
    have : 0 < 1 / (2 * t) := by positivity
    linarith
  · have h13 : 1 / (2 * t) ≤ axial i j ν d / axial i j ν R := by linarith
    rw [div_le_div_iff₀ (by positivity) hg] at h13
    linarith

/-- The point with all coordinates one. -/
def unity : Space := WithLp.toLp 2 fun _ => 1

theorem unity_apply (a : Fin 3) : unity a = 1 := rfl

theorem unity_pos : 0 < ‖unity‖ := norm_pos_iff.mpr fun h => by
  have := congrArg (fun x : Space => x 0) h
  simp [unity_apply] at this

theorem corner_smul (s R : ℕ) (u : Space) : corner R ((s:ℝ) • u) = corner (s * R) u := by
  funext a
  simp only [corner,PiLp.smul_apply,smul_eq_mul]
  push_cast
  congr 1
  ring

theorem double_multiple (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (he : Expansion i j ν) (hp : Positive i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ᶠ R : ℕ in atTop,
      s * double i j ν (s * R) ≤ C * double i j ν R ∧
        double i j ν R ≤ C * s * double i j ν (s * R) := by
  obtain ⟨a,b,ha,hab⟩ := hp
  have hb : 0 < b := by
    obtain ⟨R,h1,h2⟩ := hab.exists
    linarith
  let c := (‖unity‖ ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (pow_pos unity_pos 2)
  let m (s : ℕ) (R : ℕ) := read i j ν [.spot true ((s:ℝ) • unity),.spot true ((s:ℝ) • (2:ℝ) • unity),
    .pole false 0] R
  have hm (s : ℕ) (hs : 1 ≤ s) : ∀ᶠ R in atTop, a * c / (2 * s ^ 2) ≤ m s R ∧
      m s R ≤ 2 * b * c / s ^ 2 := by
    have hs' : (0:ℝ) < s := by exact_mod_cast hs
    have h1 := triple_point h hij hr hn he (u := (s:ℝ) • unity) (v := (s:ℝ) • (2:ℝ) • unity)
      (fun a => by simp [unity_apply,hs'.ne']) (fun a => by simp [unity_apply,hs'.ne'])
      (fun a => by
        simp only [PiLp.smul_apply,unity_apply,smul_eq_mul]
        intro h
        linarith)
    have h2 := Metric.tendsto_nhds.mp h1 (a * c / (2 * s ^ 2)) (by positivity)
    filter_upwards [h2,hab] with R h3 ⟨h4,h5⟩
    rw [dist_zero_right,Real.norm_eq_abs,abs_lt] at h3
    have h6 : 2 * coefficient i j ν R * (‖(s:ℝ) • unity‖⁻¹ * ‖(s:ℝ) • (2:ℝ) • unity‖⁻¹) =
        coefficient i j ν R * c / s ^ 2 := by
      have := unity_pos.ne'
      simp only [norm_smul,Real.norm_of_nonneg hs'.le,Real.norm_of_nonneg zero_le_two,c]
      field_simp
    rw [h6] at h3
    have h7 : a * c / s ^ 2 ≤ coefficient i j ν R * c / s ^ 2 := by gcongr
    have h8 : coefficient i j ν R * c / s ^ 2 ≤ b * c / s ^ 2 := by gcongr
    have h9 : a * c / s ^ 2 = a * c / (2 * s ^ 2) + a * c / (2 * s ^ 2) := by field_simp; norm_num
    have h10 : 2 * b * c / s ^ 2 = b * c / s ^ 2 + b * c / s ^ 2 := by ring
    have h11 : 0 < a * c / (2 * s ^ 2) := by positivity
    constructor <;> linarith
  have hu (s R : ℕ) : m s R * (double i j ν R * axial i j ν R) =
      m 1 (s * R) * (double i j ν (s * R) * axial i j ν (s * R)) := by
    have hne (R : ℕ) : double i j ν R * axial i j ν R ≠ 0 :=
      (mul_pos (Growth.double_pos h hij R) (Growth.axial_pos h hij R)).ne'
    have h1 (s R : ℕ) : m s R * (double i j ν R * axial i j ν R) =
        triple i j ν 0 (corner R ((s:ℝ) • unity)) (corner R ((s:ℝ) • (2:ℝ) • unity)) := by
      have h2 : m s R = mean i j ν R [.site true (corner R ((s:ℝ) • unity)),
          .site true (corner R ((s:ℝ) • (2:ℝ) • unity)),.pole false (corner R 0)] := rfl
      rw [h2,mean_triple h hij,corner_zero,div_mul_cancel₀ _ (hne R)]
    rw [h1,h1,corner_smul,corner_smul,Nat.cast_one,one_smul,one_smul]
  refine ⟨12 * b / a,by positivity,fun s hs => ?_⟩
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have ht : Tendsto (fun R => s * R) atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_mul_of_pos_left R hs) tendsto_id
  filter_upwards [hm s hs,ht.eventually (hm 1 le_rfl),axial_ratio h hij hf hs',
    hm 1 le_rfl] with R ⟨h1,h2⟩ ⟨h3,h4⟩ h5 _
  obtain ⟨h6,h7⟩ := h5 (s * R) (by
    push_cast
    exact mul_le_mul_of_nonneg_right (half_le_self hs'.le) (Nat.cast_nonneg R)) (by push_cast; rfl)
  have h8 := hu s R
  have p1 := Growth.double_pos h hij R
  have p2 := Growth.double_pos h hij (s * R)
  have q1 := Growth.axial_pos h hij R
  have q2 := Growth.axial_pos h hij (s * R)
  simp only [Nat.cast_one,one_pow,mul_one,div_one] at h3 h4
  constructor
  · have e1 : a * c / 2 * (double i j ν (s * R) * axial i j ν (s * R)) ≤
        2 * b * c / s ^ 2 * (double i j ν R * (2 * s * axial i j ν (s * R))) := by
      calc _ ≤ m 1 (s * R) * (double i j ν (s * R) * axial i j ν (s * R)) := by gcongr
        _ = m s R * (double i j ν R * axial i j ν R) := h8.symm
        _ ≤ _ := by gcongr
    have e2 : a * c / 2 * double i j ν (s * R) ≤ 2 * b * c / s ^ 2 * (double i j ν R * (2 * s)) := by
      refine le_of_mul_le_mul_right ?_ q2
      calc _ = _ := by ring
        _ ≤ _ := e1
        _ = _ := by ring
    have e3 : s * double i j ν (s * R) * (a * c / 2) ≤ 12 * b / a * double i j ν R * (a * c / 2) := by
      calc _ = s * (a * c / 2 * double i j ν (s * R)) := by ring
        _ ≤ s * (2 * b * c / s ^ 2 * (double i j ν R * (2 * s))) := by gcongr
        _ = 4 * b * c * double i j ν R := by field_simp; ring
        _ ≤ 6 * b * c * double i j ν R := by gcongr; norm_num
        _ = _ := by field_simp; ring
    exact le_of_mul_le_mul_right e3 (by positivity)
  · have e1 : a * c / (2 * s ^ 2) * (double i j ν R * axial i j ν R) ≤
        2 * b * c * (double i j ν (s * R) * (3 / s * axial i j ν R)) := by
      calc _ ≤ m s R * (double i j ν R * axial i j ν R) := by gcongr
        _ = m 1 (s * R) * (double i j ν (s * R) * axial i j ν (s * R)) := h8
        _ ≤ _ := by gcongr
    have e2 : a * c / (2 * s ^ 2) * double i j ν R ≤
        2 * b * c * (double i j ν (s * R) * (3 / s)) := by
      refine le_of_mul_le_mul_right ?_ q1
      calc _ = _ := by ring
        _ ≤ _ := e1
        _ = _ := by ring
    have e3 : double i j ν R * (a * c / (2 * s ^ 2)) ≤
        12 * b / a * s * double i j ν (s * R) * (a * c / (2 * s ^ 2)) := by
      calc _ = a * c / (2 * s ^ 2) * double i j ν R := by ring
        _ ≤ _ := e2
        _ = _ := by field_simp; ring
    exact le_of_mul_le_mul_right e3 (by positivity)

/-- The amplitude of the double label at any multiple of the radius. -/
theorem double_ratio (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (he : Expansion i j ν) (hp : Positive i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ᶠ R : ℕ in atTop, ∀ d : ℕ, t * R ≤ d →
      double i j ν d ≤ C / t * double i j ν R := by
  obtain ⟨C,hC,h1⟩ := double_multiple h hij hf hr hn he hp
  obtain ⟨C₀,R₀,h2⟩ := hr 2 (by norm_num)
  refine ⟨C * 2 * max 1 (4 * C₀),by positivity,fun t ht => ?_⟩
  have hb := Growth.double_pos h hij
  have ha := Growth.double_anti h hij
  rcases le_or_gt 1 t with ht1 | ht1
  · have hs : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht1)
    have hs' : t / 2 ≤ ⌊t⌋₊ := by
      have h3 := Nat.lt_floor_add_one t
      have h4 : (1:ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hs
      linarith
    filter_upwards [h1 _ hs] with R ⟨h3,_⟩ d hd
    have h4 : ⌊t⌋₊ * R ≤ d := by
      have : ((⌊t⌋₊ * R : ℕ) : ℝ) ≤ d := by
        push_cast
        exact (mul_le_mul_of_nonneg_right (Nat.floor_le ht.le) (Nat.cast_nonneg R)).trans hd
      exact_mod_cast this
    have h5 : t / 2 * double i j ν d ≤ C * double i j ν R :=
      (mul_le_mul hs' (ha h4) (hb _).le (by positivity)).trans h3
    calc double i j ν d ≤ C * 2 * 1 / t * double i j ν R := by
          rw [mul_one,div_mul_eq_mul_div,le_div_iff₀ ht]
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) ht.le) (hb _).le
  · set s := ⌈1 / t⌉₊
    have hs : 1 ≤ s := Nat.one_le_ceil_iff.mpr (by positivity)
    have hs0 : (0:ℝ) < s := by exact_mod_cast hs
    have hs1 : 1 / t ≤ s := Nat.le_ceil _
    have hs2 : s ≤ 2 / t := by
      have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / t)
      have h4 : 1 ≤ 1 / t := (one_le_div ht).mpr ht1.le
      have h5 : 2 / t = 1 / t + 1 / t := by ring
      linarith
    have hd0 : Tendsto (fun R : ℕ => R / s) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
    filter_upwards [hd0.eventually (h1 s hs),eventually_ge_atTop (max R₀ (2 * s))] with R ⟨_,h3⟩ hR d hd
    have hR0 : R₀ ≤ R := (le_max_left _ _).trans hR
    have hR1 : 2 * s ≤ R := (le_max_right _ _).trans hR
    have hR' : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    have h4 : s * (R / s) ≤ R := Nat.mul_div_le R s
    have h5 : R ≤ 2 * (s * (R / s)) := by
      have := Nat.lt_mul_div_succ R (by omega : 0 < s)
      rw [mul_add,mul_one] at this
      omega
    have h6 : R / s ≤ d := by
      have h7 : ((R / s : ℕ) : ℝ) ≤ d := by
        refine (Nat.cast_div_le (α := ℝ) (m := R) (n := s)).trans (le_trans ?_ hd)
        rw [div_le_iff₀ hs0]
        have h8 : 1 ≤ t * s := by rwa [div_le_iff₀' ht] at hs1
        nlinarith
      exact_mod_cast h7
    have h7 := h2 R hR0 (s * (R / s)) (by omega) h4
    have h8 : ((R:ℝ) / (s * (R / s) : ℕ)) ^ (2:ℝ) ≤ 4 := by
      have h9 : (R:ℝ) / (s * (R / s) : ℕ) ≤ 2 := by
        rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < s * (R / s)))]
        exact_mod_cast h5
      rw [Real.rpow_two]
      have h10 : (0:ℝ) ≤ (R:ℝ) / (s * (R / s) : ℕ) := by positivity
      nlinarith
    have hC0 : 0 < C₀ := by
      have h9 := h2 R hR0 R (by omega) le_rfl
      rw [div_self hR'.ne',Real.one_rpow,mul_one] at h9
      nlinarith [hb R]
    have h9 : double i j ν (s * (R / s)) ≤ 4 * C₀ * double i j ν R := by
      refine h7.trans ?_
      have := mul_le_mul_of_nonneg_left h8 hC0.le
      nlinarith [mul_le_mul_of_nonneg_right this (hb R).le]
    calc double i j ν d ≤ double i j ν (R / s) := ha h6
      _ ≤ C * s * double i j ν (s * (R / s)) := h3
      _ ≤ C * (2 / t) * (4 * C₀ * double i j ν R) := by gcongr; exact (hb _).le
      _ = C * 2 * (4 * C₀) / t * double i j ν R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) ht.le) (hb _).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
