module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Ward.Cone
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Arrival

@[expose] public section
noncomputable section

/-! The mean of a possibly singular reading is continuous under
simultaneous approximation by nonnegative smooth tests. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Ward

open Critical Filter MeasureTheory Real Set
open Collision (Window)
open Polar (exponential exponential_ae)
open Sphere.Probe (mean mean_map partition_map)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ A : ℝ}
    {X Y Z : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

def atField (X Y : Lp ℝ 2 Q.toMeasure) := ∫ w, Y w ∂Q.toMeasure.tilted X

theorem inner (hA : 0 < A) (h : Tame Q.toMeasure rate A X) (Y : Lp ℝ 2 Q.toMeasure) :
    ⟪Y,exponential hA h⟫_ℝ = ∫ w, Y w * exp (X w) ∂Q.toMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [exponential_ae hA h] with w hw using by rw [Real.inner_apply,hw,mul_comm]

theorem ratio (X Y : Lp ℝ 2 Q.toMeasure) :
    atField X Y = (∫ w, Y w * exp (X w) ∂Q.toMeasure) / ∫ w, exp (X w) ∂Q.toMeasure := by
  rw [atField,integral_tilted,← integral_div]
  exact integral_congr_ae (.of_forall fun _ => by dsimp only; rw [smul_eq_mul]; ring)

theorem mean_reading (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (a f : RealTest) :
    mean (Q.map fun w => c • w) a f = atField (Level.reading hu a) (Level.reading hu f) := by
  rw [ratio,mean_map,partition_map]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [reading_ae hu a,reading_ae hu f] with w hw hw' using by rw [hw,hw']; rfl
  exact integral_congr_ae ((reading_ae hu a).symm.fun_comp exp)

variable (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
include hr

theorem Positive.integrable (h : Positive hu X) (Y : Lp ℝ 2 Q.toMeasure) :
    Integrable (⇑Y) (Q.toMeasure.tilted X) := by
  obtain ⟨σ,hσ,hh⟩ := h.tame hr
  have hi := hh.exp_mem rate_pos hσ
  rw [integrable_tilted_iff (hi.integrable (by norm_num))]
  exact hi.integrable_mul (Lp.memLp Y)

theorem Positive.add_right (h : Positive hu X) (Y Z : Lp ℝ 2 Q.toMeasure) :
    atField X (Y+Z) = atField X Y + atField X Z := by
  rw [atField,integral_congr_ae ((tilted_absolutelyContinuous _ _).ae_le (Lp.coeFn_add Y Z))]
  exact integral_add' (h.integrable hr Y) (h.integrable hr Z)

theorem Positive.sub_right (h : Positive hu X) (Y Z : Lp ℝ 2 Q.toMeasure) :
    atField X (Y-Z) = atField X Y - atField X Z := by
  rw [atField,integral_congr_ae ((tilted_absolutelyContinuous _ _).ae_le (Lp.coeFn_sub Y Z))]
  exact integral_sub' (h.integrable hr Y) (h.integrable hr Z)

omit hr in
theorem smul_right (X Y : Lp ℝ 2 Q.toMeasure) (a : ℝ) :
    atField X (a • Y) = a * atField X Y := by
  rw [atField,integral_congr_ae ((tilted_absolutelyContinuous _ _).ae_le (Lp.coeFn_smul a Y))]
  exact integral_const_mul a _

theorem mean_limit (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    {a f : ℕ → RealTest} (ha : ∀ n, Window (a n))
    (hx : Tendsto (fun n => Level.reading hu (a n)) atTop (𝓝 X))
    (hy : Tendsto (fun n => Level.reading hu (f n)) atTop (𝓝 Y)) :
    Tendsto (fun n => mean (Q.map fun w => c • w) (a n) (f n)) atTop (𝓝 (atField X Y)) := by
  let Z := fun n => Level.reading hu (a n)
  obtain ⟨B,hB⟩ := hx.norm.isCompact_insert_range.bddAbove
  have hb (n) : ‖Z n‖ ≤ B := hB (mem_insert_of_mem _ (mem_range_self n))
  have hσ : 0 < B+1 := by linarith only [hb 0,norm_nonneg (Z 0)]
  have ht (n) : Tame Q.toMeasure rate (B+1) (Z n) := by
    refine (window_tame hu hr hσ (ha n) ?_).congr (reading_ae hu _).symm
    rw [← reading_sq hu]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hb n).trans (le_add_of_nonneg_right zero_le_one)) _
  have ht' : Tame Q.toMeasure rate (B+1) X :=
    (Polar.tame_closed _ _).mem_of_tendsto hx (.of_forall ht)
  have hl := Polar.exponential_tendsto hσ ht ht' hx
  have hn := hy.inner (𝕜 := ℝ) hl
  let U : Lp ℝ 2 Q.toMeasure := (memLp_const (1:ℝ)).toLp _
  have hU : ⇑U =ᵐ[Q.toMeasure] fun _ => (1:ℝ) := MemLp.coeFn_toLp _
  have he (V : Lp ℝ 2 Q.toMeasure) :
      (∫ w, U w * exp (V w) ∂Q.toMeasure) = ∫ w, exp (V w) ∂Q.toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hU] with w hw using by rw [hw,one_mul]
  have hd := (tendsto_const_nhds (x := U)).inner (𝕜 := ℝ) hl
  simp_rw [inner,he] at hd
  simp_rw [inner] at hn
  simp_rw [mean_reading hu,ratio]
  exact hn.div hd (integral_exp_pos ((ht'.exp_mem rate_pos hσ).integrable (by norm_num))).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Ward

/-! A positive increment changes the mean of the total source
by at most the mean of that increment. The Ward identity gives
this at finite windows before passage to the cone. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Ward

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Collision (State Window)
open NonGaussian (betaChi)
open Sphere.Probe (sum_window cluster_response cluster_ward transverse_comm)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {X Y Z : Lp ℝ 2 Q.toMeasure}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))

theorem sum_limit {c : ℝ} {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {a b : ℕ → RealTest}
    (hx : Tendsto (fun n => Level.reading hu (a n)) atTop (𝓝 X))
    (hy : Tendsto (fun n => Level.reading hu (b n)) atTop (𝓝 Y)) :
    Tendsto (fun n => Level.reading hu (a n+b n)) atTop (𝓝 (X+Y)) :=
  (hx.add hy).congr fun n => (map_add (Stack.readLinear hu) (a n) (b n)).symm

theorem response (hx : Positive u₀ X) (hy : Positive u₀ Y) :
    atField (X+Y) (X+Y) - atField X (X+Y) ≤ atField (X+Y) Y := by
  obtain ⟨a,ha,hl⟩ := hx.limit
  obtain ⟨b,hb,hm⟩ := hy.limit
  have ht := sum_limit hl hm
  have hr := (Sphere.calibrate hν hS hp hQ hd).2.2
  have hc (n) := sum_window (ha n) (hb n)
  refine le_of_tendsto_of_tendsto' ((mean_limit hr u₀ hc ht ht).sub
    (mean_limit hr u₀ ha hl ht)) (mean_limit hr u₀ hc ht hm) (fun n => ?_)
  erw [cluster_ward hν hS hp hQ (hc n) (hb n),transverse_comm _ _ (b n)]
  exact (cluster_response hν hS hp hQ (ha n) (hb n) (hc n)).2.1

theorem increasing (hx : Positive u₀ X) (hy : Positive u₀ Y) (hz : Positive u₀ Z) :
    atField X Z ≤ atField (X+Y) Z := by
  obtain ⟨a,ha,hl⟩ := hx.limit
  obtain ⟨b,hb,hm⟩ := hy.limit
  obtain ⟨f,hf,hn⟩ := hz.limit
  have hr := (Sphere.calibrate hν hS hp hQ hd).2.2
  refine le_of_tendsto_of_tendsto' (mean_limit hr u₀ ha hl hn)
    (mean_limit hr u₀ (fun n => sum_window (ha n) (hb n)) (sum_limit hl hm) hn) (fun n => ?_)
  exact sub_nonneg.mp (cluster_response hν hS hp hQ (ha n) (hb n) (hf n)).1

theorem monotone (hx : Positive u₀ X) (h : Positive u₀ (Y-X)) (hz : Positive u₀ Z) :
    atField X Z ≤ atField Y Z := by
  have hh := increasing hν hS hp hQ hd hx h hz
  rwa [add_sub_cancel] at hh

theorem difference (hx : Positive u₀ X) (hy : Positive u₀ Y) (h : Positive u₀ (Y-X))
    {K : ℝ} (hk : 0 ≤ K) (hz : Positive u₀ (K • Y-Z)) :
    atField Y Z - atField X Z ≤ K * atField Y (Y-X) := by
  have hr := (Sphere.calibrate hν hS hp hQ hd).2.2
  have hh := monotone hν hS hp hQ hd hx h hz
  rw [hx.sub_right hr,hy.sub_right hr,smul_right,smul_right] at hh
  have ht := response hν hS hp hQ hd hx h
  rw [add_sub_cancel] at ht
  linarith only [hh,mul_le_mul_of_nonneg_left ht hk]

theorem sandwich {V : Lp ℝ 2 Q.toMeasure} {a : ℝ} (ha : 0 ≤ a)
    (hx : Positive u₀ X) (hy : Positive u₀ Y)
    (hm : Positive u₀ (X-a • Y))
    (hl : Positive u₀ (V-(X-a • Y))) (hu : Positive u₀ (X+a • Y-V)) :
    |atField V X - atField X X| ≤ a * atField ((2:ℝ) • X) Y := by
  have hp' := hy.smul ha
  have hv : Positive u₀ V := by simpa only [add_sub_cancel] using hm.add hl
  have he := hx.add hp'
  have h₁ := monotone hν hS hp hQ hd hm hl hx
  have h₂ := monotone hν hS hp hQ hd hv hu hx
  have h₃ := difference hν hS hp hQ hd hm hx (by simpa using hp' : Positive u₀ (X-(X-a • Y)))
    zero_le_one (Z := X) (by simpa using hx.smul (le_refl (0:ℝ)))
  have hz : Positive u₀ ((1:ℝ) • (X+a • Y)-X) := by simpa using hp'
  have h₄ := difference hν hS hp hQ hd hx he (by simpa using hp' : Positive u₀ (X+a • Y-X))
    zero_le_one hz
  have h₅ := monotone hν hS hp hQ hd hx (Y := (2:ℝ) • X) (by simpa [two_smul] using hx) hy
  have h₆ := monotone hν hS hp hQ hd he (Y := (2:ℝ) • X)
    (by rw [two_smul,add_sub_add_left_eq_sub]; exact hm) hy
  rw [one_mul,sub_sub_cancel,smul_right] at h₃
  rw [one_mul,add_sub_cancel_left,smul_right] at h₄
  rw [abs_le]
  constructor
  · linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₅ ha]
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_left h₆ ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Ward
end
