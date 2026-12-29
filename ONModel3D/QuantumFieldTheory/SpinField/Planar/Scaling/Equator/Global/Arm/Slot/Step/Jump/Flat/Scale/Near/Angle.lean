module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path
import Mathlib.Tactic.Linarith

/-! At a fixed upper cut the lower wall can be removed in the
angular action. The projected bound makes the omitted initial cost
vanish independently of the terminal angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner Incidence

variable {S : Finset Sweep.Site → ℝ} {M K H T A b l N : ℝ}

variable {p k : ℝ}

private theorem clip (H : ℝ) (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
    Measurable (fun b => ∫ l in Ioo 0 (H/sin b), g (b,l)) := by
  let D := {w : ℝ × ℝ | w.2 ∈ Ioo 0 (H/sin w.1)}
  have hd : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const.div
      (continuous_sin.measurable.comp measurable_fst)))
  have hi : Measurable (fun b => ∫ l, D.indicator g (b,l)) :=
    (hg.indicator hd).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
  have he (b : ℝ) : (∫ l in Ioo 0 (H/sin b), g (b,l)) = ∫ l, D.indicator g (b,l) := by
    rw [← integral_indicator measurableSet_Ioo]
    rfl
  rw [funext he]
  exact hi

private theorem joint (S : Finset Sweep.Site → ℝ) (T H A : ℝ) :
    Measurable (fun w : ℝ × ℝ => read S T H A w.1 w.2) := by
  have hr : Measurable (fun w : ℝ × ℝ => (w.1,Path.ray w.1 w.2)) :=
    measurable_fst.prodMk (Path.continuous_ray.measurable.comp measurable_swap)
  have hu := (Path.measurable_straight_read S T H 0 A).comp hr
  exact hu

theorem measurable_truncated (S : Finset Sweep.Site → ℝ) (T H A : ℝ) :
    Measurable (truncated S T H A) := by
  let g := fun w : ℝ × ℝ => w.2 * (read S T H A w.1 w.2 - read S T H (2*A) w.1 w.2)
  have hg : Measurable g := measurable_snd.mul ((joint S T H A).sub (joint S T H (2*A)))
  exact clip H g hg

theorem action_from (hs : StripEntropy S M) (ha : 0 < A) (hH : 0 < H)
    (hp : 0 < p) (hpk : p ≤ k) (hk : k ≤ π/2) :
    IntegrableOn (row S H A) (Ioo p k) ∧
    Tendsto (fun T => W S T H 0 A (2*A) (Path.straight k) -
      W S T H 0 A (2*A) (Path.straight p)) atTop (𝓝 (∫ b in Ioo p k, row S H A b)) := by
  have hu := row_limit hs ha hH hp hk (fun T => measurable_truncated S T H A)
  refine ⟨hu.1,hu.2.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (Path.straight_action hs hT hH (show A ≤ 2*A by linarith only [ha]) hp hpk hk 0).symm

theorem full (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hk : k ∈ Ioc (0:ℝ) (1/100)) :
    IntegrableOn (row S H A) (Ioo 0 k) ∧
    Tendsto (fun T => W S T H 0 A (2*A) (Path.straight k)) atTop
      (𝓝 (∫ b in Ioo 0 k, row S H A b)) := by
  have hu := acute hk
  refine endpoint (W := fun T b => W S T H 0 A (2*A) (Path.straight b))
    (C := A * (4 * sin k * Erase.tail S 0)) hk.1
    (fun b hb => row_nonneg hs ha ⟨hb.1,hb.2.trans hu.2⟩ H)
    (fun p hp => action_from hs ha hH hp.1 hp.2.le hu.2.le) ?_ ?_
    (fun _ hε => initial_small hs he hK hh ha hH hε)
  · exact fun p _ => .of_forall fun _ =>
      integral_nonneg fun _ => F_nonneg hs (profile H p).1 _ _ _ _
  filter_upwards [eventually_ge_atTop (H/sin k)] with T hT
  exact initial hs he hK hh ha hH hk hT

theorem integrable (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hk : k ∈ Ioc (0:ℝ) (1/100)) :
    IntegrableOn (fun b => ∫ l in Ioo 0 (H/sin b), l *
      (Pose.H S b A (H/sin b) b l - Pose.H S b (2*A) (H/sin b) b l)) (Ioo 0 k) :=
  (full hs he hK hh ha hH hk).1

theorem action (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hk : k ∈ Ioc (0:ℝ) (1/100)) :
    Tendsto (fun T => W S T H 0 A (2*A) (Path.straight k)) atTop
      (𝓝 (∫ b in Ioo 0 k, ∫ l in Ioo 0 (H/sin b), l *
        (Pose.H S b A (H/sin b) b l - Pose.H S b (2*A) (H/sin b) b l))) :=
  (full hs he hK hh ha hH hk).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near
end
