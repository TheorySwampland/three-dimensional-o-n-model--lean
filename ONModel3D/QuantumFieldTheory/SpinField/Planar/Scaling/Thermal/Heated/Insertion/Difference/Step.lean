module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Axis

/-! Every difference of a bond gains one power of the radius in the prediction,
in every row and at every radius. The differences of one axis gain by
reflection positivity, those of the other axes by summation by parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (Row prediction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {hS : IsRawField S}

/-- The prediction of a difference of a bond, in the frozen unit. -/
def Decays (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (α : Fin 3 → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ n : ℕ, 0 < n → ∀ t ∈ Set.Icc 0 T,
    ∀ μ : ProbabilityMeasure (SpinConfiguration 2), Row (temperature betaChi (Unit.T ν) n t) μ →
    ∀ (d : Fin 3) (L : ℕ), r₀ ≤ L →
      (L:ℝ)^order α * prediction (temperature betaChi (Unit.T ν) n t)
        (several α (centered μ d)) L ≤ C * frozen ν n L

private theorem order_axis (α : Fin 3 → ℕ) (i : Fin 3) :
    order α = order (Function.update α i 0) + α i := by
  fin_cases i <;> simp [order] <;> omega

theorem Decays.axis (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) {T : ℝ} (h₀ : Decays ν T 0) (i : Fin 3) (α : Fin 3 → ℕ)
    (h : Decays ν T (Function.update α i 0 + Function.update α i 0)) : Decays ν T α := by
  obtain ⟨a,C₁,ha,ha',hC₁,hu⟩ := unit_ratio hν hp hb
  obtain ⟨A₀,hA₀,s₀,hs₀,h₀⟩ := h₀
  obtain ⟨A₂,hA₂,s₂,hs₂,h₂⟩ := h
  obtain ⟨C₂,_,hC₂,_,hrow,_,_⟩ := truncates
  let γ := Function.update α i 0
  let c := α i
  let m := order α
  have hm : m = order γ + c := order_axis α i
  obtain ⟨Q,hQ,hq⟩ := transfer_axis (q := ((m+3 : ℕ):ℝ)) (Nat.cast_nonneg _)
  have hC₁₀ : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hC₂₀ : 0 < C₂ := zero_lt_one.trans_le hC₂
  let r := 20 * (s₀ + s₂ + 2 * order γ + c + 2)
  let B := (4*(c:ℝ)+4)^c * (C₂ * Real.sqrt (A₀*A₂)) * 20^order γ * (C₁ * 20^a)
  have hB : 0 < B := by unfold B; positivity
  let D := (r:ℝ)^(m+3) * (2^m*2) * (C₁ * (1:ℝ))
  refine ⟨Q * ((r:ℝ)^(m+3) * (2^m*2) * (C₁ / Unit.p ν 1) + B * C₁),by
    have := Unit.p_pos hν 1; positivity,2*r,by unfold r; omega,?_⟩
  intro n hn t ht μ hμ d L hL
  let β := temperature betaChi (Unit.T ν) n t
  let X := centered μ d
  let Z := several γ X
  let Y := several α X
  have hX : Continuous X := centered_continuous μ d
  have hZ : Continuous Z := several_continuous hX γ
  have hYZ : Y = (step i)^[c] Z := several_axis α i X
  have hZd : DependsOn Z (box (1 + order γ) : Set Site) := several_depends (centered_depends μ d) γ
  have hmean : ∫ σ, Z σ ∂μ.toMeasure = 0 := several_mean hμ hX (centered_mean μ d) γ
  have hr : 1 ≤ r := by unfold r; omega
  have hLpos : 0 < L := by omega
  have hL' : (0:ℝ) < L := Nat.cast_pos.mpr hLpos
  have hFL := frozen_pos hν n L
  let W := (L:ℝ)^3 * frozen ν n L
  have hW : 0 < W := by unfold W; positivity
  have hpair (h : ℕ) (hrh : 2*r ≤ h) (hhL : h ≤ L) :
      (h:ℝ)^(((m+3 : ℕ):ℝ)) * Real.sqrt (pairing μ i Y (2*h)) ≤ B * C₁ * W := by
    have hh : 0 < h := by omega
    have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
    let N := h / (2*c+2)
    let ρ := h / 10
    have hN : N * (2*c+2) ≤ h := Nat.div_mul_le_self _ _
    have hN' : (h:ℝ) ≤ (4*c+4) * N := by
      have h₁ : h < (N+1) * (2*c+2) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self N)
      have h₂ : 4*c+4 ≤ h := by unfold r at hrh; omega
      have h₃ : h ≤ (4*c+4) * N := by
        have h₄ : 2*c+2 ≤ (2*c+2) * N := by
          have : 1 ≤ N := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          exact Nat.le_mul_of_pos_right _ this
        have h₅ : (N+1)*(2*c+2) = (2*c+2)*N + (2*c+2) := by ring
        have h₆ : (4*c+4)*N = (2*c+2)*N + (2*c+2)*N := by ring
        omega
      exact_mod_cast h₃
    have hcN : 2*c*N ≤ h := by
      refine le_trans ?_ hN
      rw [mul_comm]
      exact Nat.mul_le_mul_left N (by omega)
    let t' := 2*h - 2*c*N
    have ht' : h ≤ t' := by unfold t'; omega
    have hte : t' + 2*c*N = 2*h := by unfold t'; omega
    have hgain := pairing_gain hμ hZ hZd hmean i c N (t := t') (by unfold r at hrh; omega)
    rw [hte,← hYZ] at hgain
    have hρ : 1 + 2 * order γ ≤ ρ ∧ s₀ ≤ ρ ∧ s₂ ≤ ρ ∧ 1 ≤ ρ := by
      unfold r at hrh
      refine ⟨?_,?_,?_,?_⟩ <;> exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
    have hρt : 8*ρ + 2 < t' := by
      have : 10 * ρ ≤ h := Nat.mul_div_le h 10
      unfold r at hrh
      omega
    have hb₁ := pairing_bound hμ (fun V => hrow β μ hμ V) d γ (i := i)
      (Function.update_self i 0 α) hρ.1 hρt
    have hρ' : (0:ℝ) < ρ := Nat.cast_pos.mpr hρ.2.2.2
    have hρh : (h:ℝ) ≤ 20 * ρ := by
      have : h ≤ 20 * ρ := by
        have h₁ : h < (ρ+1) * 10 := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self ρ)
        have := hρ.2.2.2
        omega
      exact_mod_cast this
    have hFρ := frozen_pos hν n ρ
    have e₀ : prediction β X ρ ≤ A₀ * frozen ν n ρ := by
      have := h₀ n hn t ht μ hμ d ρ hρ.2.1
      simpa [order,several_zero] using this
    have e₂ : (ρ:ℝ)^(2*order γ) * prediction β (several (γ+γ) X) ρ ≤ A₂ * frozen ν n ρ := by
      have := h₂ n hn t ht μ hμ d ρ hρ.2.2.1
      have ho : order (γ+γ) = 2*order γ := by simp only [order,Pi.add_apply]; ring
      rwa [ho] at this
    have hpZ : (ρ:ℝ)^(2*order γ) * pairing μ i Z t' ≤
        (C₂ * Real.sqrt (A₀*A₂) * frozen ν n ρ)^2 := by
      have hn₀ := Detect.prediction_nonneg (β := β) X ρ
      have hn₂ := Detect.prediction_nonneg (β := β) (several (γ+γ) X) ρ
      calc
        _ ≤ (ρ:ℝ)^(2*order γ) * ((C₂ * prediction β X ρ) *
            (C₂ * prediction β (several (γ+γ) X) ρ)) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb₁) (by positivity)
        _ = C₂^2 * (prediction β X ρ * ((ρ:ℝ)^(2*order γ) *
            prediction β (several (γ+γ) X) ρ)) := by ring
        _ ≤ C₂^2 * ((A₀ * frozen ν n ρ) * (A₂ * frozen ν n ρ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul e₀ e₂ (by positivity) (by positivity)) (by positivity)
        _ = _ := by
          rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
          ring
    -- the gain at the distance h
    let K := (4*(c:ℝ)+4)^c * (C₂ * Real.sqrt (A₀*A₂)) * 20^order γ
    have hN₀ : 0 < N := Nat.cast_pos.mp (pos_of_mul_pos_right (hh'.trans_le hN') (by positivity))
    have hN₀' : (0:ℝ) < N := Nat.cast_pos.mpr hN₀
    have hY : ((h:ℝ)^m)^2 * pairing μ i Y (2*h) ≤ (K * frozen ν n ρ)^2 := by
      rcases le_or_gt 0 (pairing μ i Y (2*h)) with hs | hs
      · have h₁ : ((h:ℝ)^c)^2 ≤ ((4*(c:ℝ)+4)^c)^2 * (N:ℝ)^(2*c) := by
          have := pow_le_pow_left₀ hh'.le hN' (2*c)
          calc
            _ = (h:ℝ)^(2*c) := by ring
            _ ≤ _ := this
            _ = _ := by rw [mul_pow]; ring
        have h₃ : ((h:ℝ)^order γ)^2 ≤ (20^order γ)^2 * (ρ:ℝ)^(2*order γ) := by
          have := pow_le_pow_left₀ hh'.le hρh (2*order γ)
          calc
            _ = (h:ℝ)^(2*order γ) := by ring
            _ ≤ _ := this
            _ = _ := by rw [mul_pow]; ring
        calc
          _ = ((h:ℝ)^order γ)^2 * (((h:ℝ)^c)^2 * pairing μ i Y (2*h)) := by rw [hm]; ring
          _ ≤ ((h:ℝ)^order γ)^2 * ((((4*(c:ℝ)+4)^c)^2 * (N:ℝ)^(2*c)) * pairing μ i Y (2*h)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hs) (by positivity)
          _ = ((4*(c:ℝ)+4)^c)^2 * (((h:ℝ)^order γ)^2 * ((N:ℝ)^(2*c) * pairing μ i Y (2*h))) := by
            ring
          _ ≤ ((4*(c:ℝ)+4)^c)^2 * (((20^order γ)^2 * (ρ:ℝ)^(2*order γ)) *
              ((N:ℝ)^(2*c) * pairing μ i Y (2*h))) := by gcongr
          _ ≤ ((4*(c:ℝ)+4)^c)^2 * (((20^order γ)^2 * (ρ:ℝ)^(2*order γ)) * pairing μ i Z t') := by
            gcongr
          _ = ((4*(c:ℝ)+4)^c)^2 * (20^order γ)^2 * ((ρ:ℝ)^(2*order γ) * pairing μ i Z t') := by ring
          _ ≤ ((4*(c:ℝ)+4)^c)^2 * (20^order γ)^2 * (C₂ * Real.sqrt (A₀*A₂) * frozen ν n ρ)^2 := by
            gcongr
          _ = _ := by unfold K; ring
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.le).trans (sq_nonneg _)
    have hK : 0 ≤ K := by unfold K; positivity
    have hroot : (h:ℝ)^m * Real.sqrt (pairing μ i Y (2*h)) ≤ K * frozen ν n ρ := by
      have h₁ := Real.sqrt_le_sqrt hY
      rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),
        Real.sqrt_sq (by positivity)] at h₁
    have hratio : frozen ν n ρ ≤ C₁ * 20^a * frozen ν n h := by
      refine (frozen_ratio hν (by linarith only [ha]) hC₁ hu hn hρ.2.2.2
        (Nat.div_le_self _ _)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) ?_ (by linarith only [ha])) hC₁₀.le)
          (frozen_pos hν n h).le)
      rwa [div_le_iff₀ hρ']
    rw [Real.rpow_natCast,pow_add]
    calc
      _ = (h:ℝ)^3 * ((h:ℝ)^m * Real.sqrt (pairing μ i Y (2*h))) := by ring
      _ ≤ (h:ℝ)^3 * (K * (C₁ * 20^a * frozen ν n h)) := mul_le_mul_of_nonneg_left
        (hroot.trans (mul_le_mul_of_nonneg_left hratio hK)) (by positivity)
      _ = B * ((h:ℝ)^3 * frozen ν n h) := by unfold B K; ring
      _ ≤ B * (C₁ * W) := mul_le_mul_of_nonneg_left
        (frozen_cube hν (by linarith only [ha]) (by linarith only [ha']) hC₁ hu hn hh hhL) hB.le
      _ = _ := by ring
  have hYd : DependsOn Y (box r : Set Site) := dependsOn_box_mono (by
    have := hm
    change 1 + order α ≤ r
    change order α = _ at this
    unfold r
    omega) (several_depends (centered_depends μ d) α)
  have hYc : Continuous Y := several_continuous hX α
  have hmain := hq β μ hμ i r L Y (B * C₁ * W) hr hL hYc hYd (by positivity) hpair
  have hsup : prediction β Y r ≤ 2^m*2 := by
    have hi : Integrable Y (Detect.freeCube β r).toMeasure :=
      hYc.integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (Detect.prediction_le_integral hr hYc.measurable hi).trans ?_
    have h := integral_mono (μ := (Detect.freeCube β r).toMeasure) hi.abs
      (integrable_const (2^m*2:ℝ)) (several_bound (centered_bound μ d) α)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hone : 1 ≤ C₁ / Unit.p ν 1 * W := by
    have h := frozen_cube hν (by linarith only [ha]) (by linarith only [ha']) hC₁ hu hn
      zero_lt_one hLpos
    have hf : frozen ν n 1 = Unit.p ν 1 := by rw [frozen,min_eq_left hn]
    rw [hf,Nat.cast_one,one_pow,one_mul] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ (Unit.p_pos hν 1),one_mul]
    exact h
  rw [Real.rpow_natCast,Real.rpow_natCast] at hmain
  have hfirst : (r:ℝ)^(m+3) * prediction β Y r ≤
      (r:ℝ)^(m+3) * (2^m*2) * (C₁ / Unit.p ν 1) * W := by
    have h₁ := mul_le_mul_of_nonneg_left hsup (show (0:ℝ) ≤ (r:ℝ)^(m+3) by positivity)
    refine h₁.trans ?_
    have h₂ : (0:ℝ) ≤ (r:ℝ)^(m+3) * (2^m*2) := by positivity
    calc
      _ = (r:ℝ)^(m+3) * (2^m*2) * 1 := (mul_one _).symm
      _ ≤ (r:ℝ)^(m+3) * (2^m*2) * (C₁ / Unit.p ν 1 * W) := mul_le_mul_of_nonneg_left hone h₂
      _ = _ := by ring
  have hall := hmain.trans (mul_le_mul_of_nonneg_left (add_le_add_left hfirst _) hQ.le)
  rw [pow_add] at hall
  refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < (L:ℝ)^3 by positivity)
  calc
    _ = (L:ℝ)^m * (L:ℝ)^3 * prediction β Y L := by ring
    _ ≤ _ := hall
    _ = _ := by unfold W; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
