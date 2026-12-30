module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The prediction of one bond of a row at all radii below the heating scale
is bounded by the critical unit. The bound at one radius uses the bound at
smaller radii with a small factor, so that it closes by induction. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Finset MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Stress.Fixed.Shell (mirror)
open Detect (Row freeCube prediction)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {hS : IsRawField S}

/-- The prediction of one bond is bounded by the critical unit up to the
scale of heating, with constants common to all doses in a bounded range. -/
theorem bond_bound (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    {k₁ L : ℝ} {k₀ : ℕ} (hk : 0 < k₁) (hf : Dose.Transport.Flow ν k₀ k₁) (hL : 0 ≤ L) :
    ∃ N κ : ℝ, 0 < N ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc 0 L,
      ∀ μ : ProbabilityMeasure (SpinConfiguration 2), Row (temperature betaChi (Unit.T ν) n t) μ →
      ∀ (d : Fin 3) (h : ℕ), 1 ≤ h → (h:ℝ) ≤ κ * n →
        prediction (temperature betaChi (Unit.T ν) n t) (centered μ d) h ≤ N * Unit.p ν h := by
  obtain ⟨a,C,ha,ha',hC,hu⟩ := unit_ratio hν hp hb
  obtain ⟨r₀,D,hr₀,hD,B,hB,hs⟩ := Moment.second (ρ := a) (by linarith only [ha])
    (by linarith only [ha'])
  obtain ⟨Q,hQ,hq⟩ := Detect.transfer Current.bounded_twist (p := 29/10) (by norm_num)
  obtain ⟨C₂,D₂,hC₂,hD₂,ht⟩ := truncates
  have hP (j) := Unit.p_pos hν j
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let E := B * C * (C * 10^a)
  have hE : 0 < E := by unfold E; positivity
  let e := (4 * (Q * C))⁻¹
  have he : 0 < e := by unfold e; positivity
  -- the support of the table
  obtain ⟨M,hM,hM'⟩ : ∃ M : ℕ, 6 ≤ M ∧
      (D₂ + D₂^2) * C₂^2 * (3 / (M:ℝ))^(1/2 : ℝ) * E^2 ≤ e^2 := by
    have h₁ : Tendsto (fun M : ℕ => (3 / (M:ℝ))^(1/2 : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).rpow_const
        (p := (1/2 : ℝ)) (.inr (by norm_num))
      rwa [Real.zero_rpow (by norm_num)] at this
    have h₂ := (h₁.const_mul ((D₂ + D₂^2) * C₂^2)).mul_const (E^2)
    rw [mul_zero,zero_mul] at h₂
    obtain ⟨M,h,h'⟩ := ((h₂.eventually_le_const (pow_pos he 2)).and
      (eventually_ge_atTop 6)).exists
    exact ⟨M,h',h⟩
  obtain ⟨G,κ,h₀,hG,hκ,hκ',hh₀,hpair⟩ := pair_row hC₂ hD₂ ht hν hp hb hk hf hL hM
  -- the first radius
  obtain ⟨K,hK,hK'⟩ : ∃ K : ℕ, 2 ≤ K ∧ (1 / (K:ℝ))^(29/10 - a) ≤ e := by
    have h₁ : Tendsto (fun K : ℕ => (1 / (K:ℝ))^(29/10 - a)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).rpow_const
        (p := 29/10 - a) (.inr (by linarith only [ha']))
      rwa [Real.zero_rpow (by linarith only [ha'])] at this
    obtain ⟨K,h,h'⟩ := ((h₁.eventually_le_const he).and (eventually_ge_atTop 2)).exists
    exact ⟨K,h',h⟩
  let m := h₀ + 5 * ((D+1) * r₀)
  let l₀ := K * m
  let N := max (2 / Unit.p ν (max l₀ r₀)) (2 * (Q * C * Real.sqrt G))
  have hN : 0 < N := lt_max_of_lt_left (div_pos zero_lt_two (hP _))
  have hN₁ : 2 ≤ N * Unit.p ν (max l₀ r₀) := (div_le_iff₀ (hP _)).mp (le_max_left _ _)
  have hN₂ : 2 * (Q * C * Real.sqrt G) ≤ N := le_max_right _ _
  have hN₀ {j : ℕ} (hj : j ≤ max l₀ r₀) : 2 ≤ N * Unit.p ν j :=
    hN₁.trans (mul_le_mul_of_nonneg_left (Unit.p_antitone hν hj) hN.le)
  refine ⟨N,κ,hN,hκ,hκ',?_⟩
  intro n t htL μ hμ d h
  induction h using Nat.strong_induction_on with
  | ind H ih =>
  intro hH hHn
  let β := temperature betaChi (Unit.T ν) n t
  by_cases hl : H < l₀
  · exact (prediction_two μ d β hH).trans (hN₀ (hl.le.trans (le_max_left _ _)))
  have hH' : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have hbefore (j : ℕ) (hj : 1 ≤ j) (hjH : j < H) :
      prediction β (centered μ d) j ≤ N * Unit.p ν j :=
    ih j hjH hj ((Nat.cast_le.mpr hjH.le).trans hHn)
  let r := H / K
  have hmr : m ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_comm]; exact not_lt.mp hl)
  have hrK : r * K ≤ H := Nat.div_mul_le_self H K
  have hr : 0 < r := by unfold m at hmr; omega
  have h2r : 2 * r ≤ H := (Nat.mul_comm 2 r).trans_le ((Nat.mul_le_mul_left r hK).trans hrK)
  have hrH : (r:ℝ)/H ≤ 1/K := by
    rw [div_le_div_iff₀ hH' (Nat.cast_pos.mpr (by omega)),one_mul]
    exact_mod_cast hrK
  let W := (H:ℝ)^(29/10 : ℝ) * Unit.p ν H
  have hW : 0 < W := by have := hP H; unfold W; positivity
  -- the mirror pairing at intermediate distances
  have hmirror (h : ℕ) (hrh : 2 * r ≤ h) (hhH : h ≤ H) :
      (h:ℝ)^(29/10 : ℝ) * mirror μ (centered μ d) h ≤ (Real.sqrt G + e*N) * (C * W) := by
    have hh₅ : h₀ + 5 * ((D+1)*r₀) ≤ h := by unfold m at hmr; omega
    have hx : (D+1)*r₀ ≤ h/5 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have hDr : D*r₀ + r₀ = (D+1)*r₀ := by ring
    have hh' : (0:ℝ) < h := Nat.cast_pos.mpr (by omega)
    have hfac := bond_factor (β := β) (μ := μ) hC hP hu hr₀ hB
      (hs β inferInstance) (l := h/5) (by omega) (by omega) (hN₀ (le_max_right _ _))
      fun j hj hj' => hbefore j hj (by omega)
    have hpl : Unit.p ν (h/5) ≤ C * 10^a * Unit.p ν h := by
      refine (hu (h/5) h (by omega) (Nat.div_le_self _ _)).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) ?_ (by linarith only [ha])) hC₀.le) (hP h).le
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast (by omega : h ≤ 10 * (h/5))
    have hA : B * C * (N * Unit.p ν (h/5)) ≤ E * N * Unit.p ν h := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpl hN.le)
        (by positivity)).trans_eq ?_
      unfold E
      ring
    have hv := hpair n t htL μ hμ d h (by omega) ((Nat.cast_le.mpr hhH).trans hHn) _ hfac
    have hpow := pow_le_pow_left₀ hfac.nonneg hA 2
    have hm : mirror μ (centered μ d) h ≤ (Real.sqrt G + e*N) * Unit.p ν h := by
      rw [mirror]
      simp only [mirror_square]
      refine Real.sqrt_le_iff.mpr ⟨by have := hP h; positivity,hv.trans ?_⟩
      refine (add_le_add_right (mul_le_mul_of_nonneg_left hpow (by positivity)) _).trans ?_
      have h₁ := mul_le_mul_of_nonneg_right hM' (by have := hP h; positivity :
        0 ≤ (N * Unit.p ν h)^2)
      have h₂ := Real.sq_sqrt hG.le
      have h₃ : 0 ≤ 2 * (Real.sqrt G * (e*N)) * Unit.p ν h ^ 2 := by positivity
      calc
        _ = G * Unit.p ν h ^ 2 + (D₂ + D₂^2) * C₂^2 * (3 / (M:ℝ))^(1/2 : ℝ) * E^2 *
            (N * Unit.p ν h)^2 := by ring
        _ ≤ G * Unit.p ν h ^ 2 + e^2 * (N * Unit.p ν h)^2 := add_le_add_right h₁ _
        _ ≤ _ := by
          rw [← h₂]
          refine le_trans (le_add_of_nonneg_right h₃) (le_of_eq ?_)
          rw [Real.sqrt_sq (Real.sqrt_nonneg G)]
          ring
    have hstep := power_step (q := 29/10) hu (show 0 < h by omega) hhH
    have hone : ((h:ℝ)/H)^(29/10-a) ≤ 1 := Real.rpow_le_one (by positivity)
      ((div_le_one hH').mpr (Nat.cast_le.mpr hhH)) (by linarith only [ha'])
    calc
      _ ≤ (h:ℝ)^(29/10 : ℝ) * ((Real.sqrt G + e*N) * Unit.p ν h) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (Real.sqrt G + e*N) * ((h:ℝ)^(29/10 : ℝ) * Unit.p ν h) := by ring
      _ ≤ (Real.sqrt G + e*N) * (C * ((h:ℝ)/H)^(29/10-a) * W) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hW.le) (by positivity)
        exact mul_le_of_le_one_right hC₀.le hone
  have hfirst : (r:ℝ)^(29/10 : ℝ) * prediction β (centered μ d) r ≤ e * N * (C * W) := by
    have hstep := power_step (q := 29/10) hu hr (by omega : r ≤ H)
    have hsmall : ((r:ℝ)/H)^(29/10-a) ≤ e :=
      (Real.rpow_le_rpow (by positivity) hrH (by linarith only [ha'])).trans hK'
    calc
      _ ≤ (r:ℝ)^(29/10 : ℝ) * (N * Unit.p ν r) :=
        mul_le_mul_of_nonneg_left (hbefore r hr (by omega)) (by positivity)
      _ = N * ((r:ℝ)^(29/10 : ℝ) * Unit.p ν r) := by ring
      _ ≤ N * (C * e * W) := mul_le_mul_of_nonneg_left (hstep.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hC₀.le) hW.le)) hN.le
      _ = _ := by ring
  have hmain := hq β μ hμ r H (centered μ d) ((Real.sqrt G + e*N) * (C*W)) hr h2r
    (centered_continuous μ d) (dependsOn_box_mono hr (centered_depends μ d)) (by positivity) hmirror
  have hfour : Q * C * e = 1/4 := by unfold e; field_simp
  have hall : (H:ℝ)^(29/10 : ℝ) * prediction β (centered μ d) H ≤ N * W := by
    refine hmain.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hfirst _) hQ.le).trans ?_)
    calc
      _ = (2 * (Q * C * e) * N + Q * C * Real.sqrt G) * W := by ring
      _ ≤ N * W := by
        refine mul_le_mul_of_nonneg_right ?_ hW.le
        rw [hfour]
        linarith only [hN₂]
  have hHq : (0:ℝ) < (H:ℝ)^(29/10 : ℝ) := by positivity
  refine le_of_mul_le_mul_left (hall.trans_eq ?_) hHq
  unfold W
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
