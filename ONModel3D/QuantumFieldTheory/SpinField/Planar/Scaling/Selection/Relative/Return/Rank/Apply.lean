module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Apply.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Apply.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Fits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite row approximation gives the physical hole estimate
on each layer of discrete field bins. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (Cut)
open Recovery.Block (Generates)
open Recovery.Cell (Row information information_le measurable_local)
open Selection.Letter.Packet.Field.Plane.Vertex (finiteHoleBound stripBelow)
open Forecast (apertureRadius screenRadius windowSize belowSites)

local notation "Ω" => SpinConfiguration 2

theorem finiteHoleBound_of_fits {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (hfit : Fits ν) {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing)
    {a : ℕ → Spacing} (ha : Vanishing a) {d : ℝ} (hd : 0 < d) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ i : ℕ, ∀ x : Point 2, x 0 = 0 → ∀ {μ : FieldLaw 2} {c : ℕ → Cut},
        let b := d/(4*(1+(i:ℝ)))^2
        Generates (stripBelow b d⁻¹) μ c → ∀ j (r : Spacing), r.val ≤ b →
          finiteHoleBound ν S z a c j x r (C*((i:ℝ)+1)^6) b ε := by
  obtain ⟨k,hfit⟩ := hfit
  obtain ⟨e,D,he,hD,hcontrol⟩ := Forecast.layered_controls hν hd
  obtain ⟨hη,K,hK,hchoice⟩ := choice_power k he
  let η := min (e/2) (1/2)
  let q := 1+η/2
  let L := Real.sqrt (K*(D+1))
  let C := (800:ℝ)^q*(2+L)
  have hη' : 0 < η := hη
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)
  refine ⟨η/2,C,by positivity,hC,?_⟩
  intro i x hx μ c b hc j r hrb
  have hr := r.property
  have hb := hr.trans_le hrb
  let t := r.val/b
  have ht : 0 < t := div_pos hr hb
  have hbns := Forecast.meshBin_below hS z ha hb hc j
  let H := ((i:ℝ)+1)^6
  have hH : 1 ≤ H := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg i))
  by_cases hsmall : t ≤ 1/800
  · have hscreen := (Forecast.tendsto_screenRadius ha hb).eventually_ge_atTop 1
    have hlarge := (Forecast.tendsto_screenRatio ha hb).eventually_ge_atTop 2
    have hhole := (Forecast.tendsto_physical_radius ha hr).eventually_ge_atTop 2
    have hap := Forecast.tendsto_apertureRadius ha hr
    have hpos := hap.eventually_ge_atTop 1
    have happrox := hap.eventually hfit
    have hctl := hcontrol i ha hr hrb
    unfold finiteHoleBound
    filter_upwards [hbns,hscreen,hlarge,hhole,hpos,happrox,hctl] with n hn hs hl hh hh₁ hf hfctl
    let p := holeCenter (a n) x
    let s := screenRadius b (a n)
    let h := apertureRadius r.val (a n)
    let Q := belowSites (a n) b d⁻¹
    let A := meshBin S z (a n) c j
    let u := (h:ℝ)/s
    have hA : Measurable[information (Q : Set Site)] A :=
      (@Measurable.of_eval Ω (Row j) (fun _ => ℝ) (information (Q : Set Site)) _ A) fun o =>
        measurable_local (hn.2 o).1 (hn.2 o).2.1
    have hprob σ := bin_probability c j
      (QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Mesh.field S z (a n) σ)
    have hlo : t ≤ u := physical_ratio_le hr hb hh hs
    have hhi : u ≤ 800*t := Forecast.aperture_screen_ratio hr hb hl
    have hu : 0 < u := ht.trans_le hlo
    have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hhs : h ≤ s := by
      have h₁ : u ≤ 1 := hhi.trans (by linarith)
      exact_mod_cast (div_le_one hs').mp h₁
    have hDp : 0 ≤ D*((i:ℝ)+1)^12 := mul_nonneg hD.le (by positivity)
    have hcast : D*((i:ℝ)+1)^12*t^(2+e) ≤ D*((i:ℝ)+1)^12*u^(2+e) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hlo (by linarith)) hDp
    filter_upwards [hf s hhs p (holeCenter_plane (a n) hx),hfctl p] with m hm hcₘ
    obtain ⟨W,α,hW,hα,hprod,herr⟩ := hm Q hn.1 (Row j) A hA hprob
    have hbound := controlledRow hν hs (Forecast.belowSites_subset (a n) b d⁻¹) hn.1
      (mul_nonneg hDp (Real.rpow_nonneg hu.le _)) (hcₘ.mono hcast) hA hprob hW hα hprod herr
    refine hbound.trans ?_
    have hpow := Real.sqrt_le_sqrt (hchoice hh₁ hhs hDp)
    change _ ≤ C*H*t^q
    refine hpow.trans ?_
    rw [sqrtRatio (mul_nonneg (le_trans (by norm_num) hK) (by positivity)) hu]
    calc
      _ ≤ (L*H)*u^q := mul_le_mul_of_nonneg_right (layerSqrt hD.le
        (le_trans (by norm_num) hK) i) (Real.rpow_nonneg hu.le _)
      _ ≤ (L*H)*(800*t)^q := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le hhi hq)
        (mul_nonneg hL (le_trans (by norm_num) hH))
      _ = ((800:ℝ)^q*L)*H*t^q := by rw [Real.mul_rpow (by norm_num) ht.le]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
        apply mul_le_mul_of_nonneg_right _ (le_trans (by norm_num) hH)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (Real.rpow_nonneg (by norm_num) _)
  · unfold finiteHoleBound
    filter_upwards [hbns] with n hn
    let A := meshBin S z (a n) c j
    have hA : Measurable A := Measurable.of_eval fun o => (hn.2 o).1
    have hprob σ := bin_probability c j
      (QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Mesh.field S z (a n) σ)
    refine .of_forall fun m => (predictedDistance_two (ν := ν) (p := holeCenter (a n) x)
      (h := apertureRadius r.val (a n)) (m := m) hA hprob).trans ?_
    change 2 ≤ C*H*t^q
    have htq := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/800) (le_of_not_ge hsmall) hq
    have heq : (800:ℝ)^q*(1/800:ℝ)^q = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have h₁ : 1 ≤ (800:ℝ)^q*t^q := heq ▸ mul_le_mul_of_nonneg_left htq (Real.rpow_nonneg (by norm_num) _)
    calc
      _ = 2*1 := by norm_num
      _ ≤ (2+L)*((800:ℝ)^q*t^q) := mul_le_mul (le_add_of_nonneg_right hL) h₁ (by norm_num) (by linarith)
      _ ≤ ((2+L)*((800:ℝ)^q*t^q))*H := le_mul_of_one_le_right (by positivity) hH
      _ = _ := by dsimp [C]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
