module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Path
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Flow.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Yukawa

/-! Real potentials on bounded windows agree with their values in the extended half line. The singularity of the kernel is integrable, so all steps from a bounded reading stay finite at every point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory Set Metric
open Kernel (Space Green)
open State (Window step smear chain)
open Long.Cone.Flow (tail ordered)
open scoped ENNReal

variable {U f φ H : Space → ℝ} {K : Space → ℝ≥0∞} {r C : ℝ} {n : ℕ} {x : Space}

/-- The real kernel with the nonnegative extended kernel it represents away from the origin. -/
structure Dress (U : Space → ℝ) (K : Space → ℝ≥0∞) : Prop where
  green : Green K
  read : ∀ x, x ≠ 0 → ENNReal.ofReal (U x) = K x

/-- A real reading and its extended version, bounded and measurable. -/
structure Lifts (H : Space → ℝ) (L : Space → ℝ≥0∞) : Prop where
  measurable : Measurable H
  nonneg : ∀ x, 0 ≤ H x
  bounded : ∃ C : ℝ, ∀ x, H x ≤ C
  read : ∀ x, ENNReal.ofReal (H x) = L x

abbrev up (φ : Space → ℝ) (x : Space) : ℝ≥0∞ := ENNReal.ofReal (φ x)

theorem up_measurable (hφ : Measurable φ) : Measurable (up φ) := hφ.ennreal_ofReal

theorem Lifts.up_eq {L : Space → ℝ≥0∞} (h : Lifts H L) : up H = L := funext h.read

theorem Window.bounded (h : Window f r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, f x ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Space) r).exists_bound_of_continuousOn
    h.continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ r
  · exact (le_abs_self _).trans ((hC x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _))
  · rw [h.outside x (not_le.mp hx)]
    exact le_max_right _ _

theorem Window.lifts (h : Window f r) : Lifts f (up f) :=
  ⟨h.continuous.measurable,h.nonneg,(Window.bounded h).imp fun _ hC => hC.2,fun _ => rfl⟩

theorem lifts_one : Lifts (fun _ => 1) (1 : Space → ℝ≥0∞) :=
  ⟨measurable_const,fun _ => zero_le_one,⟨1,fun _ => le_rfl⟩,fun _ => ENNReal.ofReal_one⟩

theorem Dress.value (h : Dress U K) (hx : x ≠ 0) : U x = (K x).toReal := by
  have hp : 0 < U x := ENNReal.ofReal_pos.mp (by
    rw [h.read x hx]; exact pos_iff_ne_zero.mpr (h.green.positive x))
  rw [← h.read x hx,ENNReal.toReal_ofReal hp.le]

theorem off_point (x : Space) : ∀ᵐ y : Space, x - y ≠ 0 := by
  filter_upwards [(countable_singleton x).ae_notMem volume] with y hy
  exact fun he => hy (sub_eq_zero.mp he).symm

/-- One potential step from a bounded reading. -/
theorem Dress.hop_finite (h : Dress U K) (hφ : Window φ r) {L : Space → ℝ≥0∞} (hH : Lifts H L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, hop K (up φ) L x ≤ ENNReal.ofReal C := by
  obtain ⟨A,hA,hφ'⟩ := Window.bounded hφ
  obtain ⟨B,hB⟩ := hH.bounded
  have hb : 0 ≤ B := (hH.nonneg 0).trans (hB 0)
  refine ⟨A*B*(Kernel.mass K (r+1)).toReal,mul_nonneg (mul_nonneg hA hb) ENNReal.toReal_nonneg,
    fun x => ?_⟩
  rw [ENNReal.ofReal_mul (mul_nonneg hA hb),ENNReal.ofReal_toReal (h.green.mass_finite _)]
  have hp (y : Space) : K (x-y) * up φ y * L y ≤
      (ball (0:Space) (r+1)).indicator (fun y => ENNReal.ofReal (A*B) * K (y-x)) y := by
    by_cases hy : y ∈ ball (0:Space) (r+1)
    · rw [indicator_of_mem hy,h.green.swap x y,mul_assoc,mul_comm (ENNReal.ofReal (A*B))]
      refine mul_le_mul' le_rfl ?_
      rw [← hH.read,ENNReal.ofReal_mul hA]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hφ' y)) (ENNReal.ofReal_le_ofReal (hB y))
    · have hz : φ y = 0 := hφ.outside y (by
        rw [mem_ball_zero_iff,not_lt] at hy; linarith)
      rw [indicator_of_notMem hy,up,hz,ENNReal.ofReal_zero,mul_zero,zero_mul]
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_indicator measurableSet_ball,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (h.green.mass_translate _ _ _) _

theorem Dress.step (h : Dress U K) (hφ : Window φ r) {L : Space → ℝ≥0∞} (hH : Lifts H L) :
    Lifts (State.step U φ H) (hop K (up φ) L) := by
  obtain ⟨C,hC,hb⟩ := h.hop_finite hφ hH
  have hK := h.green.continuous.measurable
  have hL : Measurable L := hH.up_eq ▸ up_measurable hH.measurable
  have hw := hφ.continuous.measurable
  have he (x : Space) : State.step U φ H x = (hop K (up φ) L x).toReal := by
    have hae : (fun y => U (x-y) * φ y * H y) =ᵐ[volume]
        fun y => (K (x-y)).toReal * φ y * H y := by
      filter_upwards [off_point x] with y hy
      rw [h.value hy]
    have hs : Measurable fun y => (K (x-y)).toReal * φ y * H y :=
      ((hK.comp (measurable_const.sub measurable_id)).ennreal_toReal.mul hw).mul hH.measurable
    rw [State.step,integral_congr_ae hae,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hφ.nonneg y)) (hH.nonneg y))
      hs.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [off_point x] with y hy
    rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (hφ.nonneg y)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (h.green.finite _ hy),hH.read]
  have hm := hop_measurable hK (up_measurable hw) hL
  refine ⟨?_,fun x => ?_,⟨C,fun x => ?_⟩,fun x => ?_⟩
  · rw [show State.step U φ H = fun x => (hop K (up φ) L x).toReal from funext he]
    exact hm.ennreal_toReal
  · rw [he]; exact ENNReal.toReal_nonneg
  · rw [he]; exact ENNReal.toReal_le_of_le_ofReal hC (hb x)
  · rw [he]; exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb x))

theorem Dress.steps (h : Dress U K) (hφ : Window φ r) {L : Space → ℝ≥0∞} (hH : Lifts H L)
    (n : ℕ) : Lifts ((State.step U φ)^[n] H) ((hop K (up φ))^[n] L) := by
  induction n generalizing H L with
  | zero => exact hH
  | succ n ih => exact ih (h.step hφ hH)

theorem tail_eq (U φ f : Space → ℝ) (n : ℕ) :
    tail U (List.replicate n φ) f = (State.step U φ)^[n] (State.step U f fun _ => 1) := by
  induction n with
  | zero => funext x; simp [tail,State.step]
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
