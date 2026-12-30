module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Row.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Diagonal
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! Choose one nonnegative column per mesh. The weak limit alone
controls the squared error on any countable list on which the
limiting action preserves the projection identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection

open Filter MeasureTheory StatisticalMechanics
open Thermal.Exclusion.Detection.Positive.Disk.Split (Mask Column actual actual_ae norm_actual rim)
open Positive.Disk.Gibbs (column nonneg)
open Positive.Cross.Plane (State)
open Positive.Cross (Frame)
open Positive.Disk.Cone (Realizes Member)
open Selection.Threshold (Fiber)
open scoped Classical InnerProductSpace Topology

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {d : ℕ → ℕ}
    {S : ∀ i, Mask (d i)} {hd : ∀ i, 1 ≤ d i}
    {R : ℕ → State →L[ℝ] State}

theorem self_column {h : ℕ} (hh : 1 ≤ h) {B : Mask h} (c : Column B) (v : State) :
    ⟪actual hh c.project v,actual hh c.project v⟫_ℝ = ⟪v,actual hh c.project v⟫_ℝ := by
  rw [← (rim B hh).inner_map_map,← (rim B hh).inner_map_map v,L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [actual_ae hh c.project v] with p hp
  rw [hp]
  let u := c.wave p.2
  let x := rim B hh v p
  change ⟪⟪u,x⟫_ℝ • u,⟪u,x⟫_ℝ • u⟫_ℝ = ⟪x,⟪u,x⟫_ℝ • u⟫_ℝ
  rw [real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq,
    show ‖u‖ = 1 from c.unit _,one_pow,mul_one,real_inner_smul_right,real_inner_comm x u]

private theorem error_limit {h : ℕ} (hh : 1 ≤ h) {B : Mask h} (c : ℕ × ℕ → Column B)
    (v y : State) (hl : ∀ x : State,
      Tendsto (fun q => ⟪x,actual hh (c q).project v⟫_ℝ) W (𝓝 ⟪x,y⟫_ℝ)) :
    Tendsto (fun q => dist (actual hh (c q).project v) y ^ 2) W
      (𝓝 (⟪v,y⟫_ℝ - ⟪y,y⟫_ℝ)) := by
  have he := ((hl v).add_const ⟪y,y⟫_ℝ).sub ((hl y).const_mul 2)
  rw [show ⟪v,y⟫_ℝ + ⟪y,y⟫_ℝ - 2 * ⟪y,y⟫_ℝ = ⟪v,y⟫_ℝ - ⟪y,y⟫_ℝ by ring] at he
  refine he.congr fun q => ?_
  rw [dist_eq_norm,norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    self_column,real_inner_comm y (actual hh (c q).project v)]
  ring

def Candidates (U : Ultrafilter ℕ) (W : Ultrafilter (ℕ × ℕ))
    (S : ∀ i, Mask (d i)) (hd : ∀ i, 1 ≤ d i) (R : ℕ → State →L[ℝ] State) : Prop :=
  ∀ᶠ i in U, ∃ c : ℕ × ℕ → Column (S i), (∀ q, (c q).Nonneg) ∧
    ∀ v w : State, Tendsto (fun q => ⟪v,actual (hd i) (c q).project w⟫_ℝ) W (𝓝 ⟪v,R i w⟫_ℝ)

theorem select (hu : (U : Filter ℕ) ≤ atTop) (h : Candidates U W S hd R) (v : ℕ → ℕ → State)
    (hz : ∀ k, Tendsto (fun i => ⟪v k i,R i (v k i)⟫_ℝ - ⟪R i (v k i),R i (v k i)⟫_ℝ) U (𝓝 0)) :
    ∃ c : ∀ i, Column (S i), (∀ i, (c i).Nonneg) ∧
      ∀ k, Tendsto (fun i => dist (actual (hd i) (c i).project (v k i)) (R i (v k i))) U (𝓝 0) := by
  let Good (i n : ℕ) := ∃ c : Column (S i), c.Nonneg ∧
    ∀ k : Fin n, dist (actual (hd i) c.project (v k i)) (R i (v k i)) ^ 2 ≤ Lift.error n
  have hg (n : ℕ) : ∀ᶠ i in U, Good i n := by
    have hl := eventually_all.mpr fun k : Fin n => (hz k).eventually_lt_const (Lift.error_pos n)
    filter_upwards [h,hl] with i hi hi'
    obtain ⟨c,hc,ht⟩ := hi
    have hp (k : Fin n) : ∀ᶠ q in W,
        dist (actual (hd i) (c q).project (v k i)) (R i (v k i)) ^ 2 ≤ Lift.error n :=
      (error_limit (hd i) c (v k i) _ (fun x => ht x (v k i))).eventually_le_const (hi' k)
    obtain ⟨q,hq⟩ := (eventually_all.mpr hp).exists
    exact ⟨c q,hc q,hq⟩
  let m (i : ℕ) := Nat.findGreatest (Good i) i
  have hm : Tendsto m U atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [(eventually_ge_atTop n).filter_mono hu,hg n] with i hi hx
    exact Nat.le_findGreatest (P := Good i) hi hx
  have h₀ (i : ℕ) : Good i 0 := ⟨column (S i),nonneg _,fun k => Fin.elim0 k⟩
  have hok (i : ℕ) : Good i (m i) := Nat.findGreatest_spec (Nat.zero_le _) (h₀ i)
  choose c hc he using hok
  refine ⟨c,hc,fun k => ?_⟩
  have hw : Tendsto (fun i => Lift.error (m i)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  have hlim : Tendsto (fun i => dist (actual (hd i) (c i).project (v k i)) (R i (v k i)) ^ 2)
      U (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ hw
    filter_upwards [hm.eventually_gt_atTop k] with i hi
    exact he i ⟨k,hi⟩
  simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using hlim.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection
end
