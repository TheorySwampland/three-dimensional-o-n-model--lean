module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Insert

/-! Bounds away from the origin for a bounded cubic reflection positive kernel,
summable/laplacian.md (2), (3): domination by the axis, first differences, the
reflection Cauchy inequality for one Laplacian, and the decay of degree five of
`lap (lap G)` under the infrared bound for `G`. The last one is a bootstrap in
the distance, since the Laplacian of `lap G` costs the square root of
`lap (lap G)` at a quarter of the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Infrared (step)
open Radial (rad lap)

variable {K G : Site → ℝ} {m : ℕ}

/-- A bounded cubic kernel with reflection positivity at distance `m`. -/
structure Base (m : ℕ) (K : Site → ℝ) : Prop where
  cubic : Cubic K
  positive : ∀ v, Positive m K v
  bounded : ∃ C, ∀ x, |K x| ≤ C

theorem axis_normal (t : ℕ) : axis t = t • Side.axis.normal := by
  ext k; fin_cases k <;> simp [axis,Side.normal]

namespace Base

theorem axis_nonneg (h : Base m K) {t : ℕ} (ht : 2*m ≤ t) : 0 ≤ K (Decay.axis t) := by
  rw [axis_normal]
  exact (h.positive .axis).normal_nonneg ht

theorem axis_antitone (h : Base m K) {s t : ℕ} (hs : 2*m ≤ s) (hst : s ≤ t) :
    K (Decay.axis t) ≤ K (Decay.axis s) := by
  obtain ⟨C,hC⟩ := h.bounded
  rw [axis_normal,axis_normal]
  exact (h.positive .axis).normal_antitone hC hs hst

theorem paired (h : Base m K) : Paired m K K K := by
  obtain ⟨C,hC⟩ := h.bounded
  exact Positive.paired h.positive hC h.cubic.turn

theorem first (h : Base m K) {z : Site} {t : ℕ} (hz : z 0 = t) (ht : 2*m ≤ t) :
    |K z| ≤ K (Decay.axis t) := by
  have h0 := h.paired.value (z := z) (by omega)
  rw [hz,Int.toNat_natCast,← axis_normal,Real.sqrt_mul_self (h.axis_nonneg ht)] at h0
  exact h0

theorem dominated (h : Base m K) {x : Site} (hx : 2*m ≤ rad x) :
    |K x| ≤ K (Decay.axis (rad x)) := by
  obtain ⟨e,ε,hε,h0,-⟩ := exists_motion x 0
  rw [← h.cubic.motion e hε x]
  exact h.first h0 hx

theorem normal_le (h : Base m K) (v : Side) {j : ℕ} (hj : 2*m ≤ j) :
    K (j • v.normal) ≤ K (Decay.axis j) :=
  (le_abs_self _).trans (h.first (by cases v <;> simp [Side.normal]) hj)

theorem gain (h : Base m K) (hm : m ≤ 1) : Gain K fun s => K (Decay.axis s) := by
  have h0 := h.paired.gain hm (a := fun s => K (Decay.axis s)) (b := fun s => K (Decay.axis s))
    (fun v j hj => h.normal_le v (by omega)) (fun v j hj => h.normal_le v (by omega))
    (fun v j hj => (h.positive v).normal_nonneg (by omega)) (fun j hj => h.axis_nonneg (by omega))
    (fun i j hi hij => h.axis_antitone (by omega) hij)
    (fun i j hi hij => h.axis_antitone (by omega) hij)
  have hs (s : ℕ) (hs : 2 ≤ s) : Real.sqrt (K (Decay.axis s) * K (Decay.axis s)) = K (Decay.axis s) :=
    Real.sqrt_mul_self (h.axis_nonneg (by omega))
  exact ⟨fun z s d k h1 h2 => (h0.axis z s d k h1 h2).trans_eq (hs s h1),
    fun z s d k h1 h2 => (h0.diagonal z s d k h1 h2).trans_eq (hs s h1)⟩

/-- Summable/laplacian.md (3), for `G` and for `lap (lap G)`. -/
theorem slope (h : Base m K) (hm : m ≤ 1) (x : Site) (k : Fin 3) (hx : 8 ≤ rad x) :
    |K (x + step k) - K x| ≤ 16 / rad x * K (Decay.axis (rad x / 4)) :=
  (h.gain hm).slope h.cubic x k hx

theorem inserted (h : Base 0 G) : Base 1 (lap (lap G)) where
  cubic := h.cubic.lap.lap
  positive v := (h.positive v).laplace
  bounded := by
    obtain ⟨C,hC⟩ := h.bounded
    exact ⟨_,lap_bounded (lap_bounded hC)⟩

theorem crossed (h : Base 0 G) : Paired 1 (lap G) G (lap (lap G)) := by
  obtain ⟨C,hC⟩ := h.bounded
  exact Positive.cross h.positive hC h.cubic

/-- The reflection Cauchy inequality for one Laplacian across the middle plane. -/
theorem cross (h : Base 0 G) {x : Site} (hx : 2 ≤ rad x) :
    lap G x ^ 2 ≤ lap (lap G) (Decay.axis (rad x)) * G (Decay.axis (rad x)) := by
  obtain ⟨e,ε,hε,h0,-⟩ := exists_motion x 0
  have h1 := h.crossed.value (z := motion e ε x) (by omega)
  rw [h.cubic.lap.motion e hε,h0,Int.toNat_natCast,← axis_normal] at h1
  rw [← sq_abs,mul_comm]
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (Real.sq_sqrt ?_)
  exact mul_nonneg (h.axis_nonneg (by omega)) (h.inserted.axis_nonneg (by omega))

theorem cross_gain (h : Base 0 G) :
    Gain (lap G) fun s => Real.sqrt (G (Decay.axis s) * lap (lap G) (Decay.axis s)) :=
  h.crossed.gain le_rfl (fun v j _ => h.normal_le v (by omega))
    (fun v j _ => h.inserted.normal_le v (by omega))
    (fun v j _ => (h.inserted.positive v).normal_nonneg (by omega))
    (fun j _ => h.axis_nonneg (by omega)) (fun i j _ hij => h.axis_antitone (by omega) hij)
    (fun i j _ hij => h.inserted.axis_antitone (by omega) hij)

/-- The energy decays with degree five under the infrared bound. -/
theorem inserted_bound (h : Base 0 G) {C : ℝ} (hC : ∀ t : ℕ, 1 ≤ t → G (Decay.axis t) ≤ C / t) :
    ∃ A, ∀ t : ℕ, 2 ≤ t → lap (lap G) (Decay.axis t) ≤ A / (t:ℝ)^5 := by
  obtain ⟨B,hB⟩ := h.inserted.bounded
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hC0 : 0 ≤ C := by simpa using (h.axis_nonneg (t := 1) (by omega)).trans (hC 1 le_rfl)
  set A := B * 32^5 + (1280*512)^2 * C
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A,fun t => ?_⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    rw [le_div_iff₀ (by positivity)]
    rcases lt_or_ge t 32 with hl | hl
    · calc lap (lap G) (Decay.axis t) * (t:ℝ)^5 ≤ B * 32^5 := by
            gcongr
            · exact (le_abs_self _).trans (hB _)
            · exact_mod_cast hl.le
        _ ≤ A := le_add_of_nonneg_right (by positivity)
    have hq0 : (t:ℝ)/8 ≤ (t/4 : ℕ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : t ≤ t/4*8)
    have hq : (0:ℝ) < (t/4 : ℕ) := lt_of_lt_of_le (by positivity) hq0
    have h1 : G (Decay.axis (t/4)) ≤ 8*C/t := (hC _ (by omega)).trans (by
      rw [div_le_div_iff₀ hq ht0]
      nlinarith)
    have h2 : lap (lap G) (Decay.axis (t/4)) ≤ A * 8^5 / t^5 := (ih _ (by omega) (by omega)).trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ (by positivity) hq0 5
      calc A * (t:ℝ)^5 = A * 8^5 * ((t:ℝ)/8)^5 := by ring
        _ ≤ _ := by gcongr)
    have h3 : G (Decay.axis (t/4)) * lap (lap G) (Decay.axis (t/4)) ≤ (512 * A / (1280*512) / t^3)^2 := by
      have h4 : (1280*512)^2 * C ≤ A := le_add_of_nonneg_left (by positivity)
      calc _ ≤ 8*C/t * (A * 8^5 / t^5) :=
            mul_le_mul h1 h2 (h.inserted.axis_nonneg (by omega)) (by positivity)
        _ = 512^2 * A * C / t^6 := by field_simp; ring
        _ ≤ 512^2 * A * (A / (1280*512)^2) / t^6 := by
            gcongr
            rw [le_div_iff₀ (by positivity)]
            linarith
        _ = _ := by field_simp
    have h5 := h.cross_gain.laplace h.cubic.lap (t := t) (by omega)
    have h6 := Real.sqrt_le_sqrt h3
    rw [Real.sqrt_sq (by positivity)] at h6
    have h7 := (le_abs_self _).trans (h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity)))
    calc _ ≤ 1280 / (t:ℝ)^2 * (512 * A / (1280*512) / t^3) * (t:ℝ)^5 := by gcongr
      _ = A := by field_simp

end Base

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
