module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Drift
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Parity

/-! The exponential moment of all windows on one quotient. The smoothing error
is resampled on the two sublattices and the smooth part is compared with a
hidden field, uniform-phase-diagram/center/enlarge.md, lines 33–60. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total fieldFactor)
open Response (tilt level continuous_tilt)

variable {N : ℕ+} {T : Type} [Fintype T] [AddCommGroup T] {β : ℝ} {p : Site →+ T}
  {i j e a : Fin N}

theorem fieldFactor_eq (β : ℝ) (p : Site →+ T) (e : Fin N) (h : ℝ) :
    fieldFactor β p e h = partition (tilt (N := N) β p e h) / partition (action (N := N) β p) := by
  rw [fieldFactor, integral_torusLaw]
  have h1 : torusPartition N β p = partition (action (N := N) β p) := rfl
  rw [h1]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change Real.exp (h * total e σ) * Real.exp (action β p σ) = Real.exp (action β p σ + h * total e σ)
  rw [← Real.exp_add, add_comm]

theorem mean_exp_eq {I : Type*} [Fintype I] {H F : (I → Spin N) → ℝ} :
    mean H (fun σ => Real.exp (F σ)) = partition (fun σ => H σ + F σ) / partition H := by
  rw [mean, partition]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change Real.exp (F σ) * Real.exp (H σ) = Real.exp (H σ + F σ)
  rw [← Real.exp_add, add_comm]

variable [DecidableEq T] {X : Type} {P : Finset X} {W : X → Finset T}
  {w : X → Wave (T × Fin 2)} {k : ℕ} {A r z s h Φ G : ℝ} {C : Finset T}

omit [DecidableEq T] in
/-- The exponential moment of the smooth part. -/
theorem mean_exp_reading_le (hae : a ≠ e) (hai : a ≠ i) (haj : a ≠ j) (hei : e ≠ i)
    (hej : e ≠ j) (hV : WaveVariance β p i j e) (H : Windows P W w k A) (hA : 0 ≤ A)
    (hr : 0 < r) (hh : 0 < h) (hz : 0 ≤ z) (hzA : 8 * (z * A) ≤ r^2 * h)
    (hΦ : Real.log (fieldFactor β p e h) ≤ Φ)
    (hG : mean (tilt β p e h) (reading i j P w r) - mean (action β p) (reading i j P w r) ≤ G) :
    mean (action β p) (fun σ => Real.exp (z * (reading i j P w r σ -
        mean (action β p) (reading i j P w r)))) ≤
      Real.exp (Φ + z * G + P.card * (z * (A / r))^2 / h) := by
  let F : (T → Spin N) → ℝ := reading i j P w r
  have hF : Continuous F := continuous_window_reading i j P w r
  have hA' := Response.continuous_action (N := N) β p
  have hT := continuous_tilt (N := N) β p e h
  have hp0 := LeeYang.partition_pos hA'
  have hph := LeeYang.partition_pos hT
  have hz0 : 0 < partition fun σ => action β p σ + z * F σ :=
    LeeYang.partition_pos (hA'.add (continuous_const.mul hF))
  have h1 := partition_le_field (β := β) (p := p) hae hai haj hei hej
    ((Wave.total P fun x => (w x).smooth fun _ => r).scale z) hh.le
  simp only [Wave.scale_value] at h1
  have h1 : Real.log (partition fun σ => action β p σ + z * F σ) ≤
      Real.log (partition fun σ => tilt β p e h σ + z * F σ) := h1
  have h2 := log_partition_reading_le hV H hA hr hh hz hzA
  rw [fieldFactor_eq, Real.log_div hph.ne' hp0.ne'] at hΦ
  have he : (fun σ => Real.exp (z * (F σ - mean (action β p) F))) =
      fun σ => Real.exp (-(z * mean (action β p) F)) * Real.exp (z * F σ) := by
    funext σ
    rw [← Real.exp_add]
    congr 1
    ring
  change mean (action β p) (fun σ => Real.exp (z * (F σ - mean (action β p) F))) ≤ _
  rw [he, mean_const_mul, mean_exp_eq, ← Real.exp_log (div_pos hz0 hp0), ← Real.exp_add,
    Real.log_div hz0.ne' hp0.ne']
  refine Real.exp_le_exp.mpr ?_
  have h3 := mul_le_mul_of_nonneg_left hG hz
  change z * (mean (tilt β p e h) F - mean (action β p) F) ≤ z * G at h3
  have h2 : Real.log (partition fun σ => tilt β p e h σ + z * F σ) ≤
    Real.log (partition (tilt (N := N) β p e h)) + z * mean (tilt β p e h) F +
        P.card * (z * (A / r))^2 / h := h2
  linarith only [h1, h2, h3, hΦ]

/-- The exponential moment of the centered window readings on one quotient. -/
theorem mean_exp_window_le (hN : 12 ≤ N.val) (hij : i ≠ j) (hβ : 0 ≤ β) (hC : Bipartite p C)
    (hae : a ≠ e) (hai : a ≠ i) (haj : a ≠ j) (hei : e ≠ i)
    (hej : e ≠ j) (hV : WaveVariance β p i j e) (H : Windows P W w k A) (hA : 0 ≤ A)
    (hr : 0 < r) (hh : 0 < h) (hs : 0 ≤ s) (hs1 : 8 * (s * A) ≤ 1)
    (hs2 : 16 * (s * A) ≤ r^2 * h) (hΦ : Real.log (fieldFactor β p e h) ≤ Φ) (hΦ0 : 0 ≤ Φ)
    (hG0 : 0 ≤ G)
    (hG : mean (tilt β p e h) (reading i j P w r) - mean (action β p) (reading i j P w r) ≤ G) :
    mean (action β p) (fun σ => Real.exp (s * ∑ x ∈ P, ((w x).value (plane i j σ) -
        mean (action β p) fun σ => (w x).value (plane i j σ)))) ≤
      Real.exp (P.card * (8 * s * (r^2 * (A * Real.sqrt k * siteBound N (6*β))) +
        64 * (s * A)^2) + (Φ + 2 * s * G + P.card * (2 * s * (A / r))^2 / h)) := by
  have hA' := Response.continuous_action (N := N) β p
  let S (x : X) (σ : T → Spin N) : ℝ := ((w x).smooth fun _ => r).value (plane i j σ)
  let V (x : X) (σ : T → Spin N) : ℝ := (w x).value (plane i j σ)
  have hV' (x) : Continuous (V x) := continuous_reading _ i j
  have hS (x) : Continuous (S x) := continuous_reading _ i j
  let b := r^2 * (A * Real.sqrt k * siteBound N (6*β))
  have hK := siteBound_nonneg (N := N) (by positivity : 0 ≤ 6 * β)
  have hb : 0 ≤ b := by positivity
  let D (σ : T → Spin N) : ℝ := ∑ x ∈ P, (V x σ - S x σ)
  let F : (T → Spin N) → ℝ := reading i j P w r
  have hD : Continuous D := continuous_finsetSum _ fun x _ => (hV' x).sub (hS x)
  have hF : Continuous F := continuous_window_reading i j P w r
  let q : ℝ := ∑ x ∈ P, (mean (action β p) (V x) - mean (action β p) (S x))
  have hFm : mean (action β p) F = ∑ x ∈ P, mean (action β p) (S x) := by
    rw [show F = fun σ => ∑ x ∈ P, S x σ from funext fun σ => reading_eq i j P w r σ]
    exact mean_sum hA' P S hS
  have hq : -(2 * s * q) ≤ 2 * s * (P.card * (2 * b)) := by
    have h1 : |q| ≤ P.card * (2 * b) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 2 * b)
        fun x hx => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
      rw [← mean_sub _ (hV' x) (hS x) hA']
      exact abs_mean_error_le hN hij hβ hC H hA hr.le hx
    have h2 := mul_le_mul_of_nonneg_left ((neg_le_abs q).trans h1) (by positivity : 0 ≤ 2 * s)
    linarith only [h2]
  have hsum (σ : T → Spin N) : ∑ x ∈ P, (V x σ - mean (action β p) (V x)) =
      (D σ - q) + (F σ - mean (action β p) F) := by
    rw [hFm, show F σ = ∑ x ∈ P, S x σ from reading_eq i j P w r σ]
    simp only [D, q, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hle (σ : T → Spin N) : Real.exp (s * ∑ x ∈ P, (V x σ - mean (action β p) (V x))) ≤
      1/2 * (Real.exp (-(2 * s * q)) * Real.exp (2 * s * D σ) +
        Real.exp (2 * s * (F σ - mean (action β p) F))) := by
    have he1 : Real.exp (-(2 * s * q)) * Real.exp (2 * s * D σ) = Real.exp (s * (D σ - q)) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have he2 : Real.exp (2 * s * (F σ - mean (action β p) F)) =
        Real.exp (s * (F σ - mean (action β p) F)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hsum, he1, he2, mul_add, Real.exp_add]
    linarith only [sq_nonneg (Real.exp (s * (D σ - q)) -
      Real.exp (s * (F σ - mean (action β p) F)))]
  have c1 : Continuous fun σ => Real.exp (2 * s * D σ) := (continuous_const.mul hD).rexp
  have c1' : Continuous fun σ => Real.exp (-(2 * s * q)) * Real.exp (2 * s * D σ) :=
    continuous_const.mul c1
  have c2 : Continuous fun σ => Real.exp (2 * s * (F σ - mean (action β p) F)) :=
    (continuous_const.mul (hF.sub continuous_const)).rexp
  have c3 : Continuous fun σ => Real.exp (s * ∑ x ∈ P, (V x σ - mean (action β p) (V x))) :=
    (continuous_const.mul (continuous_finsetSum _ fun x _ => (hV' x).sub continuous_const)).rexp
  have h1 := mean_mono (G := fun σ => 1/2 * (Real.exp (-(2 * s * q)) * Real.exp (2 * s * D σ) +
    Real.exp (2 * s * (F σ - mean (action β p) F)))) hA' c3
      (continuous_const.mul (c1'.add c2)) hle
  have h2 := mean_const_mul (action β p) (fun σ => Real.exp (-(2 * s * q)) *
    Real.exp (2 * s * D σ) + Real.exp (2 * s * (F σ - mean (action β p) F))) (1/2)
  rw [mean_add _ c1' c2 hA',
    mean_const_mul (action β p) (fun σ => Real.exp (2 * s * D σ)) (Real.exp (-(2 * s * q)))] at h2
  have e1 := exp_error_le hN hij hβ hC H hA hr.le (by positivity : 0 ≤ 2 * s)
    (by linarith only [hs1])
  have e2 := mean_exp_reading_le hae hai haj hei hej hV H hA hr hh (by positivity : 0 ≤ 2 * s)
    (by linarith only [hs2]) hΦ hG
  let E₁ := (P.card : ℝ) * (8 * s * b + 64 * (s * A)^2)
  let E₂ := Φ + 2 * s * G + P.card * (2 * s * (A / r))^2 / h
  have hE₁ : 0 ≤ E₁ := by positivity
  have hE₂ : 0 ≤ E₂ := by positivity
  have f1 : Real.exp (-(2 * s * q)) * mean (action β p) (fun σ => Real.exp (2 * s * D σ)) ≤
      Real.exp (E₁ + E₂) := by
    refine (mul_le_mul_of_nonneg_left e1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    change -(2 * s * q) + P.card * (2 * (2 * s) * b + 16 * (2 * s * A)^2) ≤ E₁ + E₂
    have : E₁ = 2 * s * (P.card * (2 * b)) + P.card * (2 * (2 * s) * b + 16 * (2 * s * A)^2) := by
      simp only [E₁]
      ring
    linarith only [hq, this, hE₂]
  have f2 : mean (action β p) (fun σ => Real.exp (2 * s * (F σ - mean (action β p) F))) ≤
      Real.exp (E₁ + E₂) :=
    e2.trans (Real.exp_le_exp.mpr (by linarith only [hE₁]))
  refine h1.trans (h2.trans_le ?_)
  change _ ≤ Real.exp (E₁ + E₂)
  linarith only [f1, f2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
