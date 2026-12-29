module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Calibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The first response at a remote wired wall is controlled by the
first absolute prediction in the small free box. Resample the inner
box first, then apply the wire bound on its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open Selection.Observation.Estimate

variable {ν : State} {α C K H : ℝ} {R d : ℕ} {F : Observable}

private theorem wire (a : Growth ν α C)
    (hr : 1 ≤ R) (hd : R ≤ d) (hs : 16*K^2*C ≤ (d:ℝ)/R)
    (h₁ : FirstRate ν 0 R d K)
    (hf : Continuous F) (hl : DependsOn F (box R : Set Site)) :
    |first betaChi (box d) F 0| ≤
      K * leg ν d / leg ν R * ∫ σ, |F σ| ∂(freeCube (d+1)).toMeasure := by
  have hu : FreeReference ν (freeCube (d+1)) (box d) :=
    Single.reference a.free (Nat.succ_pos d)
  have hb := h₁.actual (freeCube (d+1)) hd
  rw [Single.origin,Single.origin] at hb
  have hm : harmonic betaChi (freeCube (d+1)) (box d) (box R) 1 ≤ 1/8 := by
    linarith only [hb, first_small a hr hd hs]
  have hi := Critical.Cut.box_subset hd
  rw [first_on (hu.inside _ hi).window hi hf hl,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _)
    ((hf.abs.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) ?_)
  refine .of_forall fun σ => ?_
  dsimp only
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hu.wire_le hi hm _ _).trans hb) (abs_nonneg _)

theorem first_prediction (a : Growth ν α C) (hK : 0 ≤ K) (hH : 0 < H) (hp : Pin H)
    (hr : 1 ≤ R) (hd : R ≤ d) (hs : 16*K^2*C ≤ (d:ℝ)/R)
    (h₁ : FirstRate ν 0 R d K)
    (hf : Continuous F) (hl : DependsOn F (box R : Set Site)) :
    |first betaChi (box d) F 0| ≤
      K * leg ν d / leg ν R * (H * prediction F R) := by
  let G := gibbsAverage (box (R-1)) F
  have hb := IsBoundedObservable.of_continuous hf
  have hg : Continuous G := continuous_wall _ _ hf
  have hg' : DependsOn G (box R : Set Site) :=
    (wall_dependsOn hr hb.1 hl).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have he : first betaChi (box d) G 0 = first betaChi (box d) F 0 := by
    have hw : wall betaChi (box d) G = wall betaChi (box d) F :=
      gibbsAverage_tower (Critical.Cut.box_subset ((Nat.sub_le _ _).trans hd)) hb
    rw [first,first,hw]
  rw [← he,prediction_wall hb.1]
  exact (wire a hr hd hs h₁ hg hg').trans (mul_le_mul_of_nonneg_left
    (WallGate.cube_comparison (hp _ hr) hH hr (hd.trans (Nat.le_succ _))
      (hb.gibbsAverage _) hg')
    (div_nonneg (mul_nonneg hK (leg_pos a.free _).le) (leg_pos a.free _).le))

theorem spin_response (a : Growth ν α C) (hK : 0 ≤ K)
    (hd : 1 ≤ d) (hs : 16*K^2*C ≤ (d:ℝ)/1)
    (h₁ : FirstRate ν 0 1 d K) :
    0 ≤ response betaChi (box d) Single.spin ∧
      response betaChi (box d) Single.spin ≤ K * leg ν d / leg ν 1 := by
  constructor
  · have he : response betaChi (box d) (Single.center 1) =
        response betaChi (box d) Single.spin := by
      rw [response,response,first,first,Single.center_tower (by omega : 1-1 ≤ d)]
    rw [← he]
    exact (div_pos (leg_pos a.free _) (mul_pos (by norm_num) a.constant_pos)).le.trans
      (Single.center_lower a le_rfl hd)
  have hr := Single.spin_local 1
  have hi : (∫ σ, |Single.spin 0 σ| ∂(freeCube (d+1)).toMeasure) ≤ 1 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (integrable_const (1:ℝ)) (.of_forall fun σ => ?_)).trans_eq (by simp)
    simpa only [Single.spin,Real.norm_eq_abs,norm_eq_of_mem_sphere] using
      PiLp.norm_apply_le (σ 0).val (0 : Fin 2)
  have hb := wire a le_rfl hd (by simpa only [Nat.cast_one] using hs) h₁
    (hr.continuous 0) (hr.support 0)
  exact (le_abs_self _).trans (hb.trans (mul_le_of_le_one_right
    (div_nonneg (mul_nonneg hK (leg_pos a.free _).le) (leg_pos a.free _).le) hi))

theorem response_fit {l : ℕ} {X : Fin 2 → Observable} {b W : ℝ}
    (a : Growth ν α C) (hK : 0 ≤ K) (hH : 0 < H) (hp : Pin H)
    (hr : 1 ≤ R) (hl : l ≤ R) (hd : R ≤ d) (hs : 16*K^2*C ≤ (d:ℝ)/R)
    (h₁ : FirstRate ν 0 R d K) (hx : VectorTest (box l) X)
    (h : Single.Fit ν α X l R b W) :
    |response betaChi (box d) X - b * response betaChi (box d) Single.spin| ≤
      K * H * W * Single.gain α l R * (leg ν d / leg ν l) := by
  have he := Critical.Cut.box_subset (hl.trans hd)
  have hu := (FreeReference.full a.free (box d)).inside _ he
  have hv := hx.sub (Single.spin_local l) b
  rw [← hx.response_sub (Single.spin_local l) hu.window he b]
  refine (first_prediction a hK hH hp hr hd hs h₁ (hv.continuous 0)
    ((hv.support 0).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hl)))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.2 0) hH.le)
    (div_nonneg (mul_nonneg hK (leg_pos a.free _).le) (leg_pos a.free _).le)).trans_eq ?_
  unfold Single.price
  have hr' := leg_pos a.free R
  have hl' := leg_pos a.free l
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
