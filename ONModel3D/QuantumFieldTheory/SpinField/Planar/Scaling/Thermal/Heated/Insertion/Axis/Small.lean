module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The difference of two critical bonds of different directions is small
against the thermal unit at every large radius, hence the critical state
is isotropic in the sense used for the common limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis

open Critical MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Stress.Fixed.Shell (mirror)
open Equator.Rigid (Measured)
open Bond (ball P D)
open Detect (Row)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {hS : IsRawField S}

theorem gap_continuous (d : Fin 3) : Continuous (gap d) := (gap d).continuous

theorem gap_depends (d : Fin 3) : DependsOn (gap d) (box 1 : Set Site) := by
  intro σ τ he
  have h₀ := centered_depends (XY.freeState betaChi) 0 he
  have h₁ := centered_depends (XY.freeState betaChi) d he
  change bondValue 2 (0,0) σ - bondValue 2 (0,d) σ = bondValue 2 (0,0) τ - bondValue 2 (0,d) τ
  exact congrArg₂ (· - ·) (sub_left_inj.mp h₀) (sub_left_inj.mp h₁)

/-- The critical state is a row at the end of the band. -/
theorem critical_row (hν : IsFreeBoundaryState betaChi ν) : Row betaChi ν :=
  ⟨⟨by linarith only [NonGaussian.Threshold.betaChi_pos],le_rfl⟩,
    free_unique hν NonGaussian.Threshold.free_at_chi⟩

theorem prediction_critical {X : Observable} (hX : Measurable X) (n : ℕ) :
    prediction X n = Detect.prediction betaChi X n :=
  Construction.prediction_wall hX n

theorem gap_small (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hw : Measured ν S p)
    (hb : Bond.Recovers ν hS p) {k₁ : ℝ} {k₀ : ℕ} (hk : 0 < k₁)
    (hf : Dose.Transport.Flow ν k₀ k₁) (d : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, prediction (gap d) n ≤ ε * Unit.p ν n := by
  obtain ⟨a,C,ha,ha',hC,hu⟩ := unit_ratio hν hp hb
  obtain ⟨Q,hQ,hq⟩ := Detect.transfer Current.bounded_twist (p := 29/10) (by norm_num)
  obtain ⟨N,κ,hN,hκ,_,hbond⟩ := bond_bound hν hp hb hk hf (L := 0) le_rfl
  have hP (j) := Unit.p_pos hν j
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hrow := critical_row hν
  -- a crude bound at every radius
  have hcrude (n : ℕ) (hn : 1 ≤ n) : Detect.prediction betaChi (gap d) n ≤ 2*N * Unit.p ν n := by
    obtain ⟨m,hm⟩ := exists_nat_ge ((n:ℝ)/κ)
    have hm' : (n:ℝ) ≤ κ * m := by
      rw [div_le_iff₀ hκ,mul_comm] at hm
      exact hm
    have ht : temperature betaChi (Unit.T ν) m 0 = betaChi := by simp [temperature]
    have h (i : Fin 3) := hbond m 0 ⟨le_rfl,le_rfl⟩ ν (ht.symm ▸ hrow) i n hn hm'
    rw [ht] at h
    have he : ⇑(gap d) = centered ν 0 + (-1:ℝ) • centered ν d +
        fun _ => (∫ τ, bondValue 2 (0,0) τ ∂ν.toMeasure) - ∫ τ, bondValue 2 (0,d) τ ∂ν.toMeasure := by
      funext σ
      change bondValue 2 (0,0) σ - bondValue 2 (0,d) σ = (bondValue 2 (0,0) σ - _) +
        (-1:ℝ) * (bondValue 2 (0,d) σ - _) + _
      ring
    have hmean : (∫ τ, bondValue 2 (0,0) τ ∂ν.toMeasure) = ∫ τ, bondValue 2 (0,d) τ ∂ν.toMeasure := by
      have hh := integral_turned d hν (bondValue 2 (0,0))
      exact hh.symm.trans (integral_congr_ae (.of_forall fun σ => Exterior.Rotation.bond d σ))
    rw [hmean,sub_self] at he
    have he' : ⇑(gap d) = centered ν 0 + (-1:ℝ) • centered ν d := by
      rw [he]
      funext σ
      simp
    rw [he']
    have h₀ := IsBoundedObservable.of_continuous (centered_continuous ν 0)
    have h₁ := (IsBoundedObservable.of_continuous (centered_continuous ν d)).smul (-1)
    refine (Detect.prediction_add_le h₀ h₁ n).trans ?_
    rw [Detect.prediction_smul,abs_neg,abs_one,one_mul]
    linarith only [h 0,h d]
  let η := ε / (4 * (Q * C))
  have hη : 0 < η := by unfold η; positivity
  -- mirror pairings are small
  have hmir : ∀ᶠ h : ℕ in atTop, mirror ν (gap d) h ≤ η * Unit.p ν h := by
    let δ := η / (2 * (C * 2^a))
    have hδ : 0 < δ := by unfold δ; positivity
    have h₁ := (tendsto_sub_atTop_nat 1).eventually (same d hν hS hp hw hδ)
    have h₂ := ((hb.calibration hν hp).comp (tendsto_sub_atTop_nat 1)).eventually_const_lt
      (show (1/2:ℝ) < 1 by norm_num)
    filter_upwards [h₁,h₂,eventually_ge_atTop 2] with h h₁ h₂ h₃
    have hD := Bond.D_pos hν ((h-1:ℕ):ℝ)
    have h₂' : Bond.D ν ((h-1:ℕ):ℝ) ≤ 2 * Unit.p ν (h-1) := by
      have := (lt_div_iff₀ hD).mp h₂
      linarith only [this]
    have h₄ : Unit.p ν (h-1) ≤ C * 2^a * Unit.p ν h := by
      refine (hu (h-1) h (by omega) (by omega)).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) ?_ (by linarith only [ha])) hC₀.le) (hP h).le
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast (by omega : h ≤ 2 * (h-1))
    refine (mirror_wall hν (gap_depends d) h₃).trans ?_
    rw [gap_predicted,norm_sub_rev]
    calc
      _ ≤ δ * Bond.D ν ((h-1:ℕ):ℝ) := h₁
      _ ≤ δ * (2 * (C * 2^a * Unit.p ν h)) := mul_le_mul_of_nonneg_left
        (h₂'.trans (mul_le_mul_of_nonneg_left h₄ zero_le_two)) hδ.le
      _ = _ := by unfold δ; field_simp
  obtain ⟨h₀,hh₀⟩ := eventually_atTop.mp hmir
  obtain ⟨K,hK,hK'⟩ : ∃ K : ℕ, 2 ≤ K ∧ (1 / (K:ℝ))^(29/10 - a) ≤ η / (2*N) := by
    have h₁ : Tendsto (fun K : ℕ => (1 / (K:ℝ))^(29/10 - a)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).rpow_const
        (p := 29/10 - a) (.inr (by linarith only [ha']))
      rwa [Real.zero_rpow (by linarith only [ha'])] at this
    obtain ⟨K,h,h'⟩ := ((h₁.eventually_le_const (show 0 < η / (2*N) by positivity)).and
      (eventually_ge_atTop 2)).exists
    exact ⟨K,h',h⟩
  filter_upwards [eventually_ge_atTop (K * (h₀+1))] with H hH₀
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hH₀
  have hH' : (0:ℝ) < H := Nat.cast_pos.mpr hH
  let r := H / K
  have hmr : h₀ + 1 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  have hrK : r * K ≤ H := Nat.div_mul_le_self H K
  have h2r : 2 * r ≤ H := (Nat.mul_comm 2 r).trans_le ((Nat.mul_le_mul_left r hK).trans hrK)
  have hrH : (r:ℝ)/H ≤ 1/K := by
    rw [div_le_div_iff₀ hH' (Nat.cast_pos.mpr (by omega)),one_mul]
    exact_mod_cast hrK
  let W := (H:ℝ)^(29/10 : ℝ) * Unit.p ν H
  have hW : 0 < W := by have := hP H; unfold W; positivity
  have hm (h : ℕ) (hr : 2 * r ≤ h) (hhH : h ≤ H) :
      (h:ℝ)^(29/10 : ℝ) * mirror ν (gap d) h ≤ η * (C * W) := by
    have hstep := power_step (q := 29/10) hu (show 0 < h by omega) hhH
    have hone : ((h:ℝ)/H)^(29/10-a) ≤ 1 := Real.rpow_le_one (by positivity)
      ((div_le_one hH').mpr (Nat.cast_le.mpr hhH)) (by linarith only [ha'])
    calc
      _ ≤ (h:ℝ)^(29/10 : ℝ) * (η * Unit.p ν h) :=
        mul_le_mul_of_nonneg_left (hh₀ h (by omega)) (by positivity)
      _ = η * ((h:ℝ)^(29/10 : ℝ) * Unit.p ν h) := by ring
      _ ≤ η * (C * ((h:ℝ)/H)^(29/10-a) * W) := mul_le_mul_of_nonneg_left hstep hη.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hC₀.le hone) hW.le) hη.le
  have hfirst : (r:ℝ)^(29/10 : ℝ) * Detect.prediction betaChi (gap d) r ≤ η * (C * W) := by
    have hstep := power_step (q := 29/10) hu (show 0 < r by omega) (by omega : r ≤ H)
    have hsmall := (Real.rpow_le_rpow (by positivity) hrH (by linarith only [ha'] :
      0 ≤ 29/10 - a)).trans hK'
    calc
      _ ≤ (r:ℝ)^(29/10 : ℝ) * (2*N * Unit.p ν r) :=
        mul_le_mul_of_nonneg_left (hcrude r (by omega)) (by positivity)
      _ = 2*N * ((r:ℝ)^(29/10 : ℝ) * Unit.p ν r) := by ring
      _ ≤ 2*N * (C * (η/(2*N)) * W) := mul_le_mul_of_nonneg_left (hstep.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hC₀.le) hW.le)) (by positivity)
      _ = _ := by field_simp
  have hmain := hq betaChi ν hrow r H (gap d) (η * (C*W)) (by omega) h2r (gap_continuous d)
    (dependsOn_box_mono (by omega) (gap_depends d)) (by positivity) hm
  have hall : (H:ℝ)^(29/10 : ℝ) * Detect.prediction betaChi (gap d) H ≤ ε * W := by
    refine hmain.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hfirst _) hQ.le).trans ?_)
    have he : Q * (η * (C*W) + η * (C*W)) = ε/2 * W := by unfold η; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith only [hε]) hW.le
  have hHq : (0:ℝ) < (H:ℝ)^(29/10 : ℝ) := by positivity
  rw [prediction_critical (gap_continuous d).measurable]
  refine le_of_mul_le_mul_left (hall.trans_eq ?_) hHq
  unfold W
  ring

theorem isotropic (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hw : Measured ν S p)
    (hb : Bond.Recovers ν hS p) {k₁ : ℝ} {k₀ : ℕ} (hk : 0 < k₁)
    (hf : Dose.Transport.Flow ν k₀ k₁) : Isotropic ν := by
  refine ⟨fun d => ?_,fun a ha ε hε d => ?_⟩
  · have hh := integral_turned d hν (bondValue 2 (0,0))
    exact (integral_congr_ae (.of_forall fun σ => (Exterior.Rotation.bond d σ).symm)).trans hh
  obtain ⟨b,C,hb₁,_,hC,hu⟩ := unit_ratio hν hp hb
  let K := max 1 (C * (2/a)^b)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
  filter_upwards [(tendsto_nat_floor_atTop.comp ht).eventually
    (gap_small hν hp hw hb hk hf d (show 0 < ε/K by positivity)),
    ht.eventually_ge_atTop 2] with n h₁ h₂
  have hn : (0:ℝ) < n := pos_of_mul_pos_right (zero_lt_two.trans_le h₂) ha.le
  let m := ⌊a * (n:ℝ)⌋₊
  have hm : a * n / 2 ≤ m := by
    have := Nat.lt_floor_add_one (a * (n:ℝ))
    linarith only [this,h₂]
  have hm₀ : 0 < m := Nat.cast_pos.mp ((by positivity : 0 < a * (n:ℝ) / 2).trans_le hm)
  have hP := Unit.p_pos hν n
  have hratio : Unit.p ν m ≤ K * Unit.p ν n := by
    rcases le_total m n with hle | hle
    · refine (hu m n hm₀ hle).trans (mul_le_mul_of_nonneg_right ?_ hP.le)
      refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_
        (by linarith only [hb₁])) (by linarith only [hC])) (le_max_right _ _)
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm₀) ha]
      linarith only [hm]
    exact (Unit.p_antitone hν hle).trans (le_mul_of_one_le_left hP.le (le_max_left _ _))
  have hbound := IsBoundedObservable.of_continuous (gap_continuous d)
  rw [prediction_smul,abs_of_pos (inv_pos.mpr hP),inv_mul_le_iff₀ hP]
  refine h₁.trans ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq ?_)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis
