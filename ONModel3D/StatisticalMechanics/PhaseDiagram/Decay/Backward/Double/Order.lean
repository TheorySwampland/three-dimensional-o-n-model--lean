module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Above
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Second

/-! The average mass of two double labels against an outer window at a fixed ratio of scales. The
second double label is replaced by squares of smoothed labels, and these are free. This is the
order zero of the average mass, replica/reserve.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open Filter MeasureTheory Finset
open Duration (Window window unit unit_nonneg two)
open Tensor (point)
open Threshold (BoundaryState)
open Combine (IsShell Still)
open Ratio (relative relative_pos Steady Smooth IsSource defect)
open Ratio.Far (seed)
open Ratio.Trace (slide slide_apply)
open Far.Mixed (Lower First)
open Decay.Graph.State (mass deficit)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {C : ℝ}

/-- The deficit of a smooth source of any fixed smaller scale against a shell. The distance of
the shell from the inner scale does not depend on the scale of the source. -/
theorem quiet_near (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (C : ℝ) {K : ℝ} (hK : 0 < K) : ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∀ k : ℕ,
      ∀ᶠ m : ℕ in atTop, ∀ U, IsShell i j ν (1 / 16) (1 / 8) C (2 ^ (m + Q)) U → ∀ x ∈ box (2 ^ m),
        deficit i j ν U (slide x (seed (2 ^ (m - k) / 1000))) (slide x (seed (2 ^ (m - k) / 1000)))
          ≤ K := by
  obtain ⟨μ, e, hμ, -, hs, -⟩ := Triangle.costs h hij
  have hp := Product.positive hij h
  obtain ⟨κ, hκ, M, m₀, hQ⟩ := Far.quiet hN h hij hq (1 / 16 / 2) (2 * (1 / 8)) (2 * C) (by norm_num) 0
    (K / 4) (by positivity)
  obtain ⟨M₁, n₁, hclose⟩ := response_close h hij (setting hN h hij hq).newton (1 / 8) C
    (by norm_num : (0:ℝ) < 1 / 16) 2 (by norm_num : (0:ℝ) < 1 / 32)
  refine ⟨M + M₁, fun Q hQ' k => ?_⟩
  obtain ⟨j₀, hj⟩ := Combine.short hp ⟨μ, hμ.summable, hs⟩ (k + Q) hκ
  filter_upwards [eventually_ge_atTop (m₀ + n₁ + j₀ + k)] with m hm U hU x hx
  have hstill : Still i j ν κ (m - k) (m + Q) := fun l hl hl' p hpa => by
    have h1 := hj (m - k) (by omega) (m - k) le_rfl (l - (m - k)) (by omega) p hpa
    rwa [Nat.add_sub_cancel' hl] at h1
  obtain ⟨h1, h2⟩ := hclose m (by omega) (m + Q) (by omega) U hU x (by
    have := Tensor.norm_point_le (L := 1) (Nat.two_pow_pos m) (x := x) (by rwa [one_mul])
    simpa using this)
  set V := two i j ν (unit x) U
  have hV := abs_le.mp h1
  have hV0 : 1 / 2 ≤ V := by linarith [hV.1]
  have hshell := shell_slide h hU (y := x) (h2.trans (by norm_num)) hV0
  have h3 := hQ (m - k) (by omega) (m + Q) (by omega) hstill _ hshell 0 (Radial.mem_box_iff.mpr (by simp))
  set p := seed (2 ^ (m - k) / 1000)
  have hp0 : 0 ≤ p := fun x => Ratio.Far.seed_nonneg _ x
  have e0 : slide 0 p = p := by ext z; rw [slide_apply, sub_zero]
  rw [e0] at h3
  have hback : slide x (slide (-x) U) = U := by
    ext z
    rw [slide_apply, slide_apply, sub_neg_eq_add, sub_add_cancel]
  have h4 : defect i j ν (slide x p) U U = defect i j ν p (slide (-x) U) (slide (-x) U) := by
    conv_lhs => rw [← hback]
    exact Far.defect_slide h.stationary x p _
  have h5 : slide (-x) U = V • (V⁻¹ • slide (-x) U) := by
    rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  have h6 : defect i j ν U (slide x p) (slide x p) ≤ K := by
    rw [← Far.defect_swap, h4, h5, Far.defect_scale]
    calc _ ≤ 2 ^ 2 * (K / 4) := mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith [hV.2]) 2) h3
          (hp p _ hp0) (by norm_num)
      _ = K := by ring
  exact h6

/-- The replacement of one of the two averaged double labels, with four legs of a shell at a
fixed ratio of scales. -/
theorem replace_small (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hr : Far.Replace i j ν) (C : ℝ) (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ᶠ m : ℕ in atTop, ∀ U, IsShell i j ν (1 / 16) (1 / 8) C (2 ^ (m + Q)) U →
      ‖∫ σ, charged i j (box (2 ^ m)) (fun x => ((seed (2 ^ m) x / relative i j ν m : ℝ) : ℂ))
          (fun x => ((-seed (2 ^ m) x : ℝ) : ℂ)) (seed (2 ^ m / w)) σ *
        charged i j (box (2 ^ m)) (fun x => ((seed (2 ^ m) x / relative i j ν m : ℝ) : ℂ)) 0
          (seed (2 ^ m / w)) σ * conj (window i j U σ) ^ 4 ∂ν.toMeasure‖ ≤ ε := by
  have hs := setting hN h hij hq
  have hmom := Chain.moment h hij ⟨hs.newton, Frame.wick hN h hij hq⟩
  obtain ⟨A, hA, ha⟩ := hs.amplitude
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((ha.eventually (lt_mem_nhds (half_lt_self hA))).and
    (ha.eventually (gt_mem_nhds (by linarith : A < 2 * A))))
  obtain ⟨C₁, R₂, h1⟩ := moment_double h hij hmom 1 4 64
  obtain ⟨C₂, R₃, h2⟩ := moment_window h hij hmom 1 16 |C|
  -- the constant of the four far legs
  set K := |C₁| * |C₂| * ((√2 * (2 * A)) ^ 4 * (2 ^ Q * (2 / A)) ^ 8) with hK
  have hK0 : 0 ≤ K := by positivity
  set δ := ε ^ 2 / (√K + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨w₀, hw₀, hrep⟩ := hr δ hδ0
  refine ⟨w₀, fun w hw => ?_⟩
  filter_upwards [hrep w hw, eventually_ge_atTop (R₁ + R₂ + R₃)] with m h3 hm U hU
  have hle {k : ℕ} (hk : k ≤ m) : k ≤ 2 ^ m := hk.trans Nat.lt_two_pow_self.le
  have hrel := relative_pos h hij m
  have hg := Growth.axial_pos h hij (2 ^ m)
  have hg' := Growth.axial_pos h hij (2 ^ (m + Q))
  have h2m : (0:ℝ) < 2 ^ m := by positivity
  set D := charged (N := N) i j (box (2 ^ m)) (fun x => ((seed (2 ^ m) x / relative i j ν m : ℝ) : ℂ)) 0
    (seed (2 ^ m / w)) with hD
  set E := charged (N := N) i j (box (2 ^ m)) (fun x => ((seed (2 ^ m) x / relative i j ν m : ℝ) : ℂ))
    (fun x => ((-seed (2 ^ m) x : ℝ) : ℂ)) (seed (2 ^ m / w)) with hE
  -- the replacement
  have m1 : ∫ σ, ‖E σ‖ ^ 2 ∂ν.toMeasure ≤ δ / 4 ^ m := by
    refine (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))).trans h3
    simp only [hE]
    rw [← replace_charged (Ratio.Far.seed_support _) (seed (2 ^ m)) hrel.ne' σ]
  -- the averaged double labels
  have m2 : ∫ σ, ‖D σ‖ ^ 4 ∂ν.toMeasure ≤ |C₁| * (√2 * axial i j ν (2 ^ m)) ^ 4 := by
    have h4 := h1 (2 ^ m) (by have := hle (show R₂ ≤ m by omega); exact this) (seed (2 ^ m))
      (by rw [one_mul]; exact Ratio.Far.seed_support _) (fun x => by
        rw [abs_of_nonneg (Ratio.Far.seed_nonneg _ x), le_div_iff₀ (by positivity)]
        exact Ratio.Far.seed_le _ x)
    have e1 (σ : SpinConfiguration N) : ‖D σ‖ ^ 4 = ‖(seed (2 ^ m)).sum fun x c =>
        (c : ℂ) * coord i j (σ x) ^ 2‖ ^ 4 / relative i j ν m ^ 4 := by
      have e2 : D σ = ((seed (2 ^ m)).sum fun x c => (c : ℂ) * coord i j (σ x) ^ 2) /
          (relative i j ν m : ℂ) := by
        rw [Finsupp.sum_of_support_subset _ (Ratio.Far.seed_support _) _ (by simp), sum_div]
        simp only [hD, charged, Pi.zero_apply, zero_mul, add_zero]
        refine sum_congr rfl fun x _ => ?_
        push_cast
        ring
      rw [e2, norm_div, Complex.norm_real, Real.norm_of_nonneg hrel.le, div_pow]
    simp only [e1]
    rw [integral_div, div_le_iff₀ (by positivity)]
    refine h4.trans ?_
    rw [double_unit h hij]
    calc _ ≤ |C₁| * (√2 * relative i j ν m * axial i j ν (2 ^ m)) ^ 4 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = _ := by ring
  -- the far legs
  have m3 : ∫ σ, ‖window i j U σ‖ ^ 16 ∂ν.toMeasure ≤ |C₂| * ((axial i j ν (2 ^ (m + Q)))⁻¹) ^ 8 := by
    set g := axial i j ν (2 ^ (m + Q))
    have h4 := h2 (2 ^ (m + Q)) ((show R₃ ≤ m + Q by omega).trans Nat.lt_two_pow_self.le) (g • U)
      (fun x hx => by
        have hx' : x ∈ U.support := Finsupp.support_smul hx
        have := Combine.shell_support (m := 1) (Nat.two_pow_pos (m + Q)) (by norm_num) hU hx'
        exact this) (fun x => by
        rw [Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hg', abs_of_nonneg (hU.nonneg x)]
        calc g * U x ≤ g * (|C| / (((2 ^ (m + Q) : ℕ) : ℝ) ^ 3 * g)) := by
              refine mul_le_mul_of_nonneg_left ((hU.height x).trans ?_) hg'.le
              exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
          _ = _ := by field_simp)
    have e1 (σ : SpinConfiguration N) : ‖window i j (g • U) σ‖ ^ 16 = g ^ 16 * ‖window i j U σ‖ ^ 16 := by
      rw [Ratio.window_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hg'.le, mul_pow]
    simp only [e1] at h4
    rw [integral_const_mul, show √g ^ 16 = g ^ 8 by
      rw [show 16 = 2 * 8 from rfl, pow_mul, Real.sq_sqrt hg'.le]] at h4
    have h5 : ∫ σ, ‖window i j U σ‖ ^ 16 ∂ν.toMeasure ≤ C₂ * g ^ 8 / g ^ 16 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    refine h5.trans ?_
    have e2 : C₂ * g ^ 8 / g ^ 16 = C₂ * (g⁻¹) ^ 8 := by field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  -- the sizes of the axial values
  have a1 : 2 ^ m * axial i j ν (2 ^ m) ≤ 2 * A := by
    have := (hR₁ (2 ^ m) (hle (by omega))).2.le
    push_cast at this; exact this
  have a2 : (axial i j ν (2 ^ (m + Q)))⁻¹ ≤ 2 ^ m * (2 ^ Q * (2 / A)) := by
    have := (hR₁ (2 ^ (m + Q)) ((show R₁ ≤ m + Q by omega).trans Nat.lt_two_pow_self.le)).1.le
    push_cast at this
    rw [pow_add] at this
    rw [inv_le_iff_one_le_mul₀ hg']
    have e1 : 2 ^ m * (2 ^ Q * (2 / A)) * axial i j ν (2 ^ (m + Q)) =
        2 / A * (2 ^ m * 2 ^ Q * axial i j ν (2 ^ (m + Q))) := by ring
    rw [e1]
    calc (1:ℝ) = 2 / A * (A / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hmain := four_legs (ν := ν) (E := E) (F := D) (Z := window i j U) (continuous_charged _ _ _ _)
    (continuous_charged _ _ _ _) (Duration.continuous_window i j U)
  have h6 : ‖∫ σ, E σ * D σ * conj (window i j U σ) ^ 4 ∂ν.toMeasure‖ ^ 4 ≤ δ ^ 2 * K := by
    refine hmain.trans ?_
    have n1 : 0 ≤ ∫ σ, ‖E σ‖ ^ 2 ∂ν.toMeasure := integral_nonneg fun _ => by positivity
    have n2 : 0 ≤ ∫ σ, ‖D σ‖ ^ 4 ∂ν.toMeasure := integral_nonneg fun _ => by positivity
    have n3 : 0 ≤ ∫ σ, ‖window i j U σ‖ ^ 16 ∂ν.toMeasure := integral_nonneg fun _ => by positivity
    calc _ ≤ (δ / 4 ^ m) ^ 2 * (|C₁| * (√2 * axial i j ν (2 ^ m)) ^ 4 *
          (|C₂| * (2 ^ m * (2 ^ Q * (2 / A))) ^ 8)) := by
          refine mul_le_mul (pow_le_pow_left₀ n1 m1 2) (mul_le_mul m2 (m3.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hg'.le) a2 8)
              (abs_nonneg _))) n3 (by positivity)) (mul_nonneg n2 n3) (by positivity)
      _ = δ ^ 2 * (|C₁| * |C₂| * ((√2 * (2 ^ m * axial i j ν (2 ^ m))) ^ 4 *
          (2 ^ Q * (2 / A)) ^ 8)) := by
          rw [show (4:ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
          field_simp
      _ ≤ _ := by
          rw [hK]
          gcongr
  have h7 : δ ^ 2 * K ≤ ε ^ 4 := by
    have h8 : K ≤ (√K + 1) ^ 2 := by
      nlinarith [Real.sq_sqrt hK0, Real.sqrt_nonneg K]
    calc δ ^ 2 * K ≤ δ ^ 2 * (√K + 1) ^ 2 := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = ε ^ 4 := by rw [hδ]; field_simp
  exact le_of_pow_le_pow_left₀ (by norm_num) hε.le (h6.trans h7)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
