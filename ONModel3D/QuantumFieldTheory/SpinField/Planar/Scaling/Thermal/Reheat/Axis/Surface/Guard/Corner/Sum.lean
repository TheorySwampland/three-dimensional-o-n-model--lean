module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The information between two panels at different scales in a finite free
volume, given a true record. The number of pairs of sites is paid for by
the two precisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Equator.Window.Ramp (Panel)
open Equator.Window.Bridge (Channel panel table expense)
open Detect.Window.Bridge (Calibration)
open Detect.Window.Prediction (magnetic_pos magnetic_sq volume)
open Equator.Arm.Opening.Guard.Corner (Local second precision_part level empty_site)

variable {β C D ν M c X u T₁ T₂ : ℝ} {m r q : ℕ} {Λ S : Finset Site} {o : Site} {Y Z : Panel}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}

private theorem weight_unit (a : Calibration β μ D C ν) (t : ℕ) :
    M / boxSum μ t * (D * Equator.Window.Prediction.magnetic μ t)^2 = M * D^2 / ((t:ℝ)+1)^3 := by
  have hx := a.free.boxSum_pos t
  rw [mul_pow,magnetic_sq a.free]
  field_simp

private theorem price_unit (a : Calibration β μ D C ν) (t : ℕ) :
    4 * M * D^2 / (((t:ℝ)+1)^3 * (D * Equator.Window.Prediction.magnetic μ t)^2) = 4 * (M / boxSum μ t) := by
  have hx := a.free.boxSum_pos t
  have hd := zero_lt_one.trans_le a.one
  rw [volume a.free]
  field_simp

theorem finite (a : Calibration β μ D C ν) (hM : 0 ≤ M) (hr : m ≤ r) (hq : 8*r ≤ q)
    (hms : (q:ℝ)*Thermal.m β ≤ 1)
    (hm : Local D C ν M c m) (hX : 0 < X) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hY : Y.Fits (move o (box (2*r))) T₁)
    (hZ : Z.Fits (move o (box (2*q)) \ move o (box q)) T₂)
    (h₁ : T₁/X ≤ M / boxSum μ r) (h₂ : T₂/X ≤ M / boxSum μ q)
    (hy : ∀ x ∈ Y.support, ∀ z ∈ S, c * r ≤ ‖x - z‖)
    (hz : ∀ x ∈ Z.support, ∀ z ∈ S, c * q ≤ ‖x - z‖)
    (hv : move o (box (4*q)) ⊆ Λ) (l : Y.support ⊆ Λ) (v : Z.support ⊆ Λ) (hu : 0 < u) :
    (table ∅ X (empty_site (Λ := Λ))).info (panel Y X l) (panel Z X v)
      (freeGraph a.free.pos.le Λ) (observedSites Λ S) ≤
        level C D M m u (Equator.Window.Prediction.magnetic μ q / Equator.Window.Prediction.magnetic μ r) := by
  have hmr : (r:ℝ)*Thermal.m β ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show r ≤ q by omega))
      (m_nonneg (Length.in_band a.free.band))).trans hms
  obtain ⟨G,hG,ha,hGr⟩ := a.window r hmr
  obtain ⟨G',hG',ha',hGq⟩ := a.window q hms
  have hm₁ : 1 ≤ m := by have := hm.eight; omega
  have hr₁ : 1 ≤ r := by omega
  have hq₁ : 1 ≤ q := by omega
  have hD := zero_lt_one.trans_le a.one
  have hxr := a.free.boxSum_pos r
  have hxq := a.free.boxSum_pos q
  have hmono : M / boxSum μ q ≤ M / boxSum μ r :=
    div_le_div_of_nonneg_left hM hxr (a.free.boxSum_mono (by omega))
  have hnr : 0 ≤ M / boxSum μ r := div_nonneg hM hxr.le
  have hnq : 0 ≤ M / boxSum μ q := div_nonneg hM hxq.le
  let B := table ∅ X (empty_site (Λ := Λ))
  let A₁ := panel Y X l
  let A₂ := panel Z X v
  let g := freeGraph a.free.pos.le Λ
  let O := observedSites Λ S
  let W := 256 * expense C m^2 * u * (Equator.Window.Prediction.magnetic μ q / Equator.Window.Prediction.magnetic μ r) + second C m / u^6
  let w := M * D^2 / ((r:ℝ)+1)^3 * (M * D^2 / ((q:ℝ)+1)^3) * W
  have hW : 0 ≤ W := by
    have := magnetic_pos a.free q
    have := magnetic_pos a.free r
    unfold W second
    positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hp₀ (z) : B.price z ≤ 0 := by
    simpa using Equator.Window.Bridge.table_price (D := ∅) (M := 0) empty_site hX ⟨by simp,by simp⟩ z
  have hp₁ (z) : A₁.price z ≤ 2 * (M / boxSum μ r) :=
    (Equator.Window.Bridge.panel_price Y X l hX hT₁ hY z).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have hp₂ (z) : A₂.price z ≤ 2 * (M / boxSum μ q) :=
    (Equator.Window.Bridge.panel_price Z X v hX hT₂ hZ z).trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  have hE : 0 ≤ 4 * M * D^2 := by positivity
  have ht (h : ℝ) (hh : h ∈ Set.Icc (0:ℝ) 1) (k : ℝ) (hk : k ∈ Set.Icc (0:ℝ) 1)
      (i : ↥Y.support × Fin 2) (j : ↥Z.support × Fin 2) :
      (A₁.amp i * A₂.amp j)^2 * (B.join (A₁.line A₂ h k)).moment g O
        (A₁.color i) (A₂.color j) (A₁.atSite i) (A₂.atSite j) 2 ≤ w := by
    have hs₁ (z) : (A₁.scale (Real.sqrt h)).price z ≤ 2 * (M / boxSum μ r) := by
      rw [Channel.price_scale,Real.sq_sqrt hh.1]
      exact (mul_le_of_le_one_left (A₁.price_nonneg z) hh.2).trans (hp₁ z)
    have hs₂ (z) : (A₂.scale (Real.sqrt k)).price z ≤ 2 * (M / boxSum μ q) := by
      rw [Channel.price_scale,Real.sq_sqrt hk.1]
      exact (mul_le_of_le_one_left (A₂.price_nonneg z) hk.2).trans (hp₂ z)
    have hb₂ (j) : 0 ≤ (A₂.scale (Real.sqrt k)).amp j :=
      mul_nonneg (Real.sqrt_nonneg _) (Equator.Window.Bridge.panel_nonneg ..)
    have hi := i.1.property
    have hj := mem_sdiff.mp (hZ.1 j.1.property)
    have hroot := roots (μ := μ) (c := c) (M := M) (S := S)
      (o := o) a.free hG hG' ha ha'
      (by rw [hGq,volume a.free]; exact le_mul_of_one_le_left hxq.le (one_le_pow₀ a.one))
      hr hq hm hv B (A₁.scale (Real.sqrt h)) (A₂.scale (Real.sqrt k))
      (fun e => (notMem_empty _ e.1.property).elim) (fun e => hY.1 e.1.property)
      (fun e => by
        rcases e with e|e|e
        · exact (notMem_empty _ e.1.property).elim
        · exact mul_nonneg (Real.sqrt_nonneg _) (Equator.Window.Bridge.panel_nonneg ..)
        exact hb₂ e) hb₂
      (fun z => by
        refine le_trans ?_ (precision_part hG hm₁ hr hE hm.small)
        rw [hGr,price_unit a,Channel.price_join,Channel.price_join]
        linarith only [hp₀ z,hs₁ z,hs₂ z,hmono])
      (fun z => by
        refine le_trans ?_ (precision_part hG' hm₁ (by omega) hE hm.small)
        rw [hGq,price_unit a]
        linarith only [hs₂ z,hnq])
      (A₁.atSite i) (A₂.atSite j)
      ⟨hY.1 hi,hj.1,hj.2,hy _ hi,hz _ j.1.property⟩ (A₁.color i) (A₂.color j) hu
    rw [hGr,hGq] at hroot
    have hamp : (A₁.amp i * A₂.amp j)^2 ≤ M / boxSum μ r * (M / boxSum μ q) := by
      rw [mul_pow]
      exact mul_le_mul ((Equator.Window.Bridge.panel_sq Y X l hX hY i).trans h₁)
        ((Equator.Window.Bridge.panel_sq Z X v hX hZ j).trans h₂) (sq_nonneg _) hnr
    have hpos : 0 ≤ (B.join (A₁.line A₂ h k)).moment g O
        (A₁.color i) (A₂.color j) (A₁.atSite i) (A₂.atSite j) 2 :=
      integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    refine (mul_le_mul hamp hroot hpos (mul_nonneg hnr hnq)).trans_eq ?_
    rw [mul_div_mul_left _ _ hD.ne']
    unfold w
    rw [← weight_unit a r,← weight_unit a q]
    ring
  have hc₁ : (Fintype.card (↥Y.support × Fin 2) : ℝ) ≤ 250 * (r:ℝ)^3 := by
    have := Equator.Window.Bridge.site_count hr₁ hY.1
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    push_cast
    linarith only [this]
  have hc₂ : (Fintype.card (↥Z.support × Fin 2) : ℝ) ≤ 250 * (q:ℝ)^3 := by
    have := Equator.Window.Bridge.site_count hq₁ (hZ.1.trans sdiff_subset)
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    push_cast
    linarith only [this]
  have hfrac (t : ℕ) : (t:ℝ)^3 * (M * D^2 / ((t:ℝ)+1)^3) ≤ M * D^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (le_add_of_nonneg_right zero_le_one) _) (by positivity)
  refine (Channel.info_le B A₁ A₂ g O (D := 62500 * (M * D^2)^2 * W)
    fun h hh k hk => ?_).trans_eq (by unfold level W; ring)
  unfold Channel.total
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => ht h hh k hk i j).trans ?_
  rw [sum_const,sum_const,card_univ,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  refine (mul_le_mul hc₁ (mul_le_mul_of_nonneg_right hc₂ hw)
    (by positivity) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (hfrac r) (hfrac q) (by positivity) (by positivity))
    (show (0:ℝ) ≤ 62500 by norm_num)) hW) |>.trans_eq (by ring)
  unfold w
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner
end
