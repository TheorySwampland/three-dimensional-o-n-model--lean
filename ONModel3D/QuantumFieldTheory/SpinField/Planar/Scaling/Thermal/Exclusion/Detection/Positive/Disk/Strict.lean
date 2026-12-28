module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Portion

/-! Strict positivity on the physical cone transfers null events to
all trial vectors, including signed ones. Only positive representatives
and the weak physical projection are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Cone

open Selection.Threshold (Fiber)
open Positive.Cross (Frame Space)
open Mixing (Projection PositivePlane)

variable {ι : Type*} {u : Ultrafilter ι} {P : Fiber} {χ : P.Charge}
  {F : Frame P (u : Filter ι)} {V W : ι → Space} {r x : P.E}
  {s : ι → Set (SpinConfiguration 2)} {B : ℝ}

theorem part_limit (hs : ∀ i, MeasurableSet (s i))
    (hw : Tendsto (fun i => Domination.mass (W i) (s i)) (u : Filter ι) (𝓝 0))
    (hb : ∀ᶠ i in u, ‖V i‖ ≤ B) :
    Tendsto (fun i => ⟪plus (hs i) (V i),W i⟫_ℝ) (u : Filter ι) (𝓝 0) := by
  have ht : Tendsto (fun i => ‖part (hs i) (W i)‖) (u : Filter ι) (𝓝 0) := by
    have ha := hw.sqrt
    rw [Real.sqrt_zero] at ha
    exact ha.congr fun i => by rw [← part_norm (hs i),Real.sqrt_sq (norm_nonneg _)]
  have hd := ht.const_mul B
  rw [mul_zero] at hd
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hd
  filter_upwards [hb] with i hi
  rw [Real.norm_eq_abs,plus_part (hs i)]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right ((plus_le _ _).trans hi) (norm_nonneg _))

variable [CompleteSpace P.E]

theorem portion_zero (hc : PositivePlane F) (ho : Mixing.Order P χ) (hr : Separates P r)
    (hw : Tendsto (fun i => dist (W i) (F.lift i r)) (u : Filter ι) (𝓝 0))
    (hs : ∀ i, MeasurableSet (s i))
    (hm : Tendsto (fun i => Domination.mass (W i) (s i)) (u : Filter ι) (𝓝 0))
    (hb : ∀ᶠ i in u, ‖V i‖ ≤ B) (hB : 0 ≤ B) :
    Projection F (fun i => plus (hs i) (V i)) 0 :=
  vanishes hc ho hr hw hB (hb.mono fun _ hi => (plus_le _ _).trans hi)
    (.of_forall fun _ => plus_nonneg _ _) (part_limit hs hm hb)

theorem contiguous (hc : PositivePlane F) (ho : Mixing.Order P χ) (hr : Separates P r)
    (hw : Tendsto (fun i => dist (W i) (F.lift i r)) (u : Filter ι) (𝓝 0))
    (hv : Tendsto (fun i => dist (V i) (F.lift i x)) (u : Filter ι) (𝓝 0)) :
    Domination.Contiguous (u : Filter ι) W V := by
  have hn : Tendsto (fun i => ‖V i‖) (u : Filter ι) (𝓝 ‖x‖) := by
    apply (F.norm x).congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) ?_ hv
    intro i
    rw [dist_comm,Real.dist_eq,dist_eq_norm]
    exact abs_norm_sub_norm_le ..
  have hb := hn.eventually_le_const (lt_add_one _)
  have hb' : ∀ᶠ i in u, ‖-V i‖ ≤ ‖x‖ + 1 := by simpa only [norm_neg] using hb
  have hB : 0 ≤ ‖x‖ + 1 := by positivity
  intro s hs hm
  have ha := evaluate (portion_zero hc ho hr hw hs hm hb hB)
    (hb.mono fun _ hi => (plus_le _ _).trans hi) hv
  have hd := evaluate (portion_zero (V := fun i => -V i) hc ho hr hw hs hm hb' hB)
    (hb'.mono fun _ hi => (plus_le _ _).trans hi) hv
  have he := ha.sub hd
  rw [sub_self] at he
  exact he.congr fun i => (parts (hs i) (V i)).symm

end Cone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
