module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Dilation

/-! Only the weak projections of the near insertion against a
one-point orbit are compared. The charge powers at the two ends
cancel when the observation distance is dilated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Topology InnerProductSpace
open Wall (Observable Pair)
open Delete.Exterior (Motion PointField)
open Selection.Threshold (Fiber)
open Axial (shifted)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {K : Family N Axial.width}
  {P : Fiber} [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {v : P.E}
  {d t r y : ℝ} {F W : ι → Observable} {Q : ℝ × ℕ × ι → Pair}

def Matched (A : Frame P l) (G : Motion P) (v : P.E) (K : Family N Axial.width)
    (d t r : ℝ) (F W : ι → Observable) : Prop :=
  ∀ᶠ a : ℝ in atTop, Tendsto (fun z : ℕ × ι =>
    r^d * ⟪vector K d (r*t) W z,A.lift z.2 (G.L r (G.orbit d v a))⟫_ℝ -
    ⟪vector K d t F z,A.lift z.2 (G.orbit d v a)⟫_ℝ) (atTop.curry l) (𝓝 0)

theorem scaled (G : Motion P) (A : Frame P l) (v : P.E) (K : Family N Axial.width)
    (d : ℝ) (hr : 0 < r) (ht : 0 < t) (hy : t < y) (W : ι → Observable) (z : ℕ × ι) :
    reading A (G.orbit d v) K d (r*t) W (r*y) z =
    y^(2*d) * (r^d * ⟪vector K d (r*t) W z,A.lift z.2 (G.L r (G.orbit d v (y-t)))⟫_ℝ) := by
  rw [reading,← mul_sub,G.act d v hr (sub_pos.mpr hy),map_smul,real_inner_smul_right,
    Real.mul_rpow hr.le (ht.trans hy).le,show 2*d = d+d by ring,Real.rpow_add hr]
  ring

theorem Matched.compare (h : Matched A G v K d t r F W) (hr : 0 < r) (ht : 0 < t)
    (hk : PointField A (G.orbit d v) d K) (hn : Tendsto N l atTop)
    (hf : Test l N t F) (hw : Test l N (r*t) W)
    (hx : Represents l atTop Axial.width d (sample K) Q)
    (hy : Delete.Exterior.Represents l atTop (shifted N K d) d Q) :
    ∀ᶠ y : ℝ in atTop, Tendsto
      (fun z => value W Q (r*y) z - value F Q y z) (atTop.curry l) (𝓝 0) := by
  have h₁ : Tendsto (fun y : ℝ => y-t) atTop atTop :=
    tendsto_atTop.mpr fun a => (eventually_ge_atTop (a+t)).mono fun _ ha => le_sub_iff_add_le.mpr ha
  have h₂ : Tendsto (fun y : ℝ => r*y) atTop atTop := tendsto_id.const_mul_atTop hr
  filter_upwards [h₁.eventually h,h₂.eventually (replace hk hn (mul_pos hr ht) hw hx hy),
    replace hk hn ht hf hx hy,eventually_gt_atTop t] with y hz hw' hf' hy'
  have he := (hw'.add (hz.const_mul (y^(2*d)))).sub hf'
  rw [mul_zero,zero_add,sub_zero] at he
  refine he.congr fun z => ?_
  rw [scaled G A v K d hr ht hy',reading]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase
end
