module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Window
import Mathlib.Tactic.FieldSimp

/-! The window bound for cubes and continuous functions of the projected spins,
in the form used by the angle integration, uniform-phase-diagram/center/enlarge.md,
lines 26–46. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open Filter MeasureTheory LeeYang LayerBridge.Capacity PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState)
open QuantumFieldTheory.SpinField.Critical.Charge (planar)
open Response (tilt)

variable {N : ℕ+} {β : ℝ} {i j e a : Fin N}

/-- The radial scale which brings a planar vector into the unit disc. -/
def discScale (v : Fin 2 → ℝ) : ℝ := max 1 (Real.sqrt (v 0 ^ 2 + v 1 ^ 2))

theorem discScale_pos (v : Fin 2 → ℝ) : 0 < discScale v := one_pos.trans_le (le_max_left _ _)

theorem disc_sq_le (v : Fin 2 → ℝ) :
    (v 0 / discScale v)^2 + (v 1 / discScale v)^2 ≤ 1 := by
  rw [div_pow, div_pow, ← add_div, div_le_one (pow_pos (discScale_pos v) 2)]
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 1 (Real.sqrt (v 0 ^ 2 + v 1 ^ 2))) 2
  rwa [Real.sq_sqrt (by positivity)] at h

/-- A spin with a given projection to the plane, after radial truncation. -/
def coordinate (i j a : Fin N) (v : Fin 2 → ℝ) (k : Fin N) : ℝ :=
  if k = i then v 0 / discScale v else if k = j then v 1 / discScale v else
    if k = a then Real.sqrt (1 - (v 0 / discScale v)^2 - (v 1 / discScale v)^2) else 0

theorem coordinate_norm (hij : i ≠ j) (hai : a ≠ i) (haj : a ≠ j) (v : Fin 2 → ℝ) :
    ‖(WithLp.toLp 2 (coordinate i j a v) : SpinSpace N)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [Real.norm_eq_abs, sq_abs]
  have h := sum_outside hij fun k => coordinate i j a v k ^ 2
  have h1 : ∑ k ∈ outside i j, coordinate i j a v k ^ 2 =
      1 - (v 0 / discScale v)^2 - (v 1 / discScale v)^2 := by
    rw [Finset.sum_eq_single a]
    · simp only [coordinate, hai, haj, ite_false, ite_true]
      exact Real.sq_sqrt (by linarith only [disc_sq_le v])
    · intro k hk hka
      rw [mem_outside] at hk
      simp [coordinate, hk.1, hk.2, hka]
    · intro hn
      exact absurd (mem_outside.mpr ⟨hai, haj⟩) hn
  have h2 : coordinate i j a v i = v 0 / discScale v := by simp [coordinate]
  have h3 : coordinate i j a v j = v 1 / discScale v := by simp [coordinate, hij.symm]
  rw [h1, h2, h3] at h
  linarith only [h]

def planeSpin (hij : i ≠ j) (hai : a ≠ i) (haj : a ≠ j) (v : Fin 2 → ℝ) : Spin N :=
  ⟨WithLp.toLp 2 (coordinate i j a v), mem_sphere_zero_iff_norm.mpr (coordinate_norm hij hai haj v)⟩

theorem continuous_planeSpin (hij : i ≠ j) (hai : a ≠ i) (haj : a ≠ j) :
    Continuous (planeSpin (N := N) hij hai haj) := by
  have h0 : Continuous fun v : Fin 2 → ℝ => v 0 := continuous_apply 0
  have h1 : Continuous fun v : Fin 2 → ℝ => v 1 := continuous_apply 1
  have hs : Continuous discScale := continuous_const.max ((h0.pow 2).add (h1.pow 2)).sqrt
  have hd (b : Fin 2) : Continuous fun v : Fin 2 → ℝ => v b / discScale v :=
    (continuous_apply b).div₀ hs fun v => (discScale_pos v).ne'
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
  unfold coordinate
  split_ifs
  exacts [hd 0, hd 1, ((continuous_const.sub ((hd 0).pow 2)).sub ((hd 1).pow 2)).sqrt,
    continuous_const]

theorem planar_planeSpin (hij : i ≠ j) (hai : a ≠ i) (haj : a ≠ j) (s : Spin N) :
    planar i j (planeSpin hij hai haj fun b => s.val (axis i j b)).val = planar i j s.val := by
  let v : Fin 2 → ℝ := fun b => s.val (axis i j b)
  have h0 : v 0 = s.val i := by simp [v, axis]
  have h1 : v 1 = s.val j := by simp [v, axis]
  have hs : discScale v = 1 := by
    refine max_eq_left (Real.sqrt_le_one.mpr ?_)
    rw [h0, h1]
    have := radius_nonneg (I := Unit) hij () fun _ => s
    unfold radius at this
    linarith only [this]
  have e0 : (planeSpin hij hai haj v).val i = s.val i := by
    change coordinate i j a v i = _
    simp [coordinate, hs, h0]
  have e1 : (planeSpin hij hai haj v).val j = s.val j := by
    change coordinate i j a v j = _
    simp [coordinate, hs, h1, hij.symm]
  change planar i j (planeSpin hij hai haj v).val = _
  unfold planar
  rw [e0, e1]

theorem error_le {m : ℕ} (hm : 0 < m) {A s ς κ : ℝ} (hA : 0 ≤ A) (hs : 0 < s) (hς : 0 < ς)
    (hκ : 0 < κ) : error (Angle.cube m).card (s * A) ς (κ / 2) ≤
      2 * Angle.windowError m A s ς κ := by
  have hk : (0:ℝ) < (m:ℝ)^3 := by positivity
  have hq : 0 < Real.sqrt ((m:ℝ)^3) := Real.sqrt_pos.mpr hk
  have hqq : Real.sqrt ((m:ℝ)^3) * Real.sqrt ((m:ℝ)^3) = (m:ℝ)^3 := Real.mul_self_sqrt hk.le
  have h1 : (κ / 2) ^ (126/125 : ℝ) ≤ κ ^ (126/125 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h2 : (κ / 2) ^ (1/250 : ℝ) ≤ κ ^ (1/250 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h3 : s * A * (κ / 2) ^ (1/250 : ℝ) / (Real.sqrt ((m:ℝ)^3) * ς) ≤
      s * A * κ ^ (1/250 : ℝ) / (ς * Real.sqrt ((m:ℝ)^3)) := by
    rw [mul_comm ς]
    gcongr
  have h4 : (s * A * Real.sqrt ((m:ℝ)^3) * ς^2 + (s * A)^2) / (m:ℝ)^3 =
      s * A * ς^2 / Real.sqrt ((m:ℝ)^3) + s^2 * A^2 / (m:ℝ)^3 := by
    rw [add_div, mul_pow]
    congr 1
    rw [div_eq_div_iff hk.ne' hq.ne']
    linear_combination s * A * ς^2 * hqq
  have h5 : (s * A)^2 / ((m:ℝ)^3 * (ς^2 * (κ / 2))) =
      2 * (s^2 * A^2 / ((m:ℝ)^3 * κ * ς^2)) := by
    field_simp
  have p1 : 0 ≤ s * A * ς^2 / Real.sqrt ((m:ℝ)^3) := by positivity
  have p2 : 0 ≤ s^2 * A^2 / (m:ℝ)^3 := by positivity
  have p3 : 0 ≤ κ ^ (126/125 : ℝ) := by positivity
  have p4 : 0 ≤ s * A * κ ^ (1/250 : ℝ) / (ς * Real.sqrt ((m:ℝ)^3)) := by positivity
  rw [error, Angle.card_cube]
  push_cast
  rw [h4, h5]
  unfold Angle.windowError
  linarith only [h1, h3, p1, p2, p3, p4]

theorem windowError_nonneg {m : ℕ} {A s ς κ : ℝ} (hA : 0 ≤ A) (hs : 0 < s) (hς : 0 < ς)
    (hκ : 0 < κ) : 0 ≤ Angle.windowError m A s ς κ := by
  unfold Angle.windowError
  positivity

/-- The window input of the angle integration. -/
theorem windowBound (hN : 12 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hij : i ≠ j) (hei : e ≠ i) (hej : e ≠ j)
    (hV : ∀ (c : Covering) (n : ℕ), WaveVariance β (c.map n) i j e) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hR : FieldResponse β e C₀) : Angle.WindowBound N β i j := by
  classical
  obtain ⟨a, -, hai, haj⟩ := exists_axis (by omega : 4 ≤ N.val) i j e
  obtain ⟨K, hK, hB⟩ := exists_window_bound hN hβ hz hij hei hej hV hC₀ hR
  refine ⟨2 * K + 64, by positivity, ?_⟩
  intro c m Θ _ Y A s ς κ hm hA hs hς hς1 hκ hκ1 hsm hY hP hYA ε hε
  have hE : 0 ≤ Angle.windowError m A s ς κ := windowError_nonneg hA hs hς hκ
  rcases hA.eq_or_lt with rfl | hA
  · have h0 (θ) (ω) : Y θ ω = 0 := abs_nonpos_iff.mp (hYA θ ω)
    refine .of_forall fun n P τ _ => ?_
    have hc := Response.continuous_action (N := N) β (c.map n)
    simp only [h0, Finset.sum_const_zero, mul_zero, Real.exp_zero, mean_const hc, Real.log_one,
      zero_add]
    positivity
  let S := Angle.cube m
  have hS : S.Nonempty := Finset.card_pos.mp (by rw [Angle.card_cube]; positivity)
  let Z (θ : Θ) (u : S × Fin 2 → ℝ) : ℝ :=
    Y θ fun y => planeSpin hij hai haj fun b => u (y, b)
  have hZ (θ) : Continuous (Z θ) := (hY θ).comp (continuous_pi fun y =>
    (continuous_planeSpin hij hai haj).comp (continuous_pi fun b => continuous_apply (y, b)))
  let η := ε / (2 * (s + 1))
  have hη : 0 < η := by positivity
  have hsη : s * η ≤ ε / 2 := by
    have : s * η = ε / 2 * (s / (s + 1)) := by simp only [η]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨s₀, hs₀, -, hnear⟩ := exists_common_field hβ hz c e
    (f := fun (θ : Θ) (σ : SpinConfiguration N) => Z θ (localPlane i j S σ))
    (fun θ => (hZ θ).comp (continuous_localPlane i j S)) hη one_pos
  have h32 : 32 * (s * A) ≤ ς^2 * (κ / 2) := by
    have h1 : 0 ≤ 2 * K * (s * A) := by positivity
    linarith only [hsm, h1]
  filter_upwards [hnear, hB c S hS Z hZ A hA (fun θ u _ => hYA θ _) s ς (κ / 2) hs.le hς hς1
    (by positivity) (by linarith) h32 (ε / 2) (by positivity)] with n hn hmain P τ hsep
  have hA' := Response.continuous_action (N := N) β (c.map n)
  have hread (x : c.Cell n) (σ : c.Cell n → Spin N) :
      Z (τ x) (windowReading (c.map n) i j S x σ) = Y (τ x) (σ ∘ Angle.chart (c.map n) m x) :=
    hP (τ x) _ _ fun y => planar_planeSpin hij hai haj (σ (Angle.chart (c.map n) m x y))
  have hm0 (x : c.Cell n) : mean (action (N := N) β (c.map n)) (fun σ => Y (τ x) (σ ∘ Angle.chart (c.map n) m x)) =
      ∫ σ, Z (τ x) (localPlane i j S σ) ∂(fieldState β (c.map n) e 0).toMeasure := by
    rw [← mean_place S (hZ (τ x)) x 0, tilt_zero]
    exact congrArg _ (funext fun σ => (hread x σ).symm)
  let ρ (x : c.Cell n) : ℝ := ∫ ω, Z (τ x) (localPlane i j S ω) ∂(isotropicState N β).toMeasure
  have h1 := hmain P τ fun x hx y hy hxy d d' => hsep x hx y hy hxy d d'
  simp only [hread] at h1
  have hYc (x : c.Cell n) : Continuous fun σ : c.Cell n → Spin N =>
      Y (τ x) (σ ∘ Angle.chart (c.map n) m x) - ρ x := by
    have h : Continuous fun σ : c.Cell n → Spin N => σ ∘ Angle.chart (c.map n) m x :=
      continuous_pi fun y => continuous_apply (Angle.chart (c.map n) m x y)
    exact ((hY (τ x)).comp h).sub continuous_const
  have hsum : Continuous fun σ : c.Cell n → Spin N =>
      s * ∑ x ∈ P, (Y (τ x) (σ ∘ Angle.chart (c.map n) m x) - ρ x) :=
    continuous_const.mul (continuous_finsetSum _ fun x _ => hYc x)
  have hpos : 0 < mean (action (N := N) β (c.map n)) (fun σ =>
      Real.exp (s * ∑ x ∈ P, (Y (τ x) (σ ∘ Angle.chart (c.map n) m x) - ρ x))) := by
    rw [mean_exp_eq]
    exact div_pos (LeeYang.partition_pos (hA'.add hsum)) (LeeYang.partition_pos hA')
  have he : (fun σ : c.Cell n → Spin N =>
      Real.exp (s * ∑ x ∈ P, Y (τ x) (σ ∘ Angle.chart (c.map n) m x))) = fun σ =>
        Real.exp (s * ∑ x ∈ P, ρ x) *
          Real.exp (s * ∑ x ∈ P, (Y (τ x) (σ ∘ Angle.chart (c.map n) m x) - ρ x)) := by
    funext σ
    rw [← Real.exp_add, Finset.sum_sub_distrib]
    congr 1
    ring
  have h2 := Real.log_le_log hpos h1
  rw [Real.log_exp] at h2
  change Real.log (mean (action (N := N) β (c.map n)) _) ≤ _
  rw [he, mean_const_mul, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  have h3 : ∑ x ∈ P, ρ x ≤ (∑ x ∈ P, mean (action (N := N) β (c.map n)) fun σ =>
      Y (τ x) (σ ∘ Angle.chart (c.map n) m x)) + Fintype.card (c.Cell n) * η := by
    have h4 : ∑ x ∈ P, ρ x ≤ ∑ x ∈ P, ((mean (action (N := N) β (c.map n)) fun σ =>
        Y (τ x) (σ ∘ Angle.chart (c.map n) m x)) + η) := Finset.sum_le_sum fun x _ => by
      rw [hm0]
      have := (abs_le.mp (hn (τ x) 0 le_rfl hs₀.le)).1
      linarith only [this]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h4
    have h5 : (P.card : ℝ) ≤ Fintype.card (c.Cell n) := Nat.cast_le.mpr (Finset.card_le_univ P)
    have h6 := mul_le_mul_of_nonneg_right h5 hη.le
    linarith only [h4, h6]
  have h7 := mul_le_mul_of_nonneg_left h3 hs.le
  have ht : (0:ℝ) ≤ Fintype.card (c.Cell n) := Nat.cast_nonneg _
  have h8 := mul_le_mul_of_nonneg_left hsη ht
  have h9 : K * error S.card (s * A) ς (κ / 2) ≤
      (2 * K + 64) * Angle.windowError m A s ς κ := by
    have h10 := mul_le_mul_of_nonneg_left (error_le hm hA.le hs hς hκ) hK.le
    linarith only [h10, hE]
  have h11 := mul_le_mul_of_nonneg_left h9 ht
  linarith only [h2, h7, h8, h11]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
