module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Generation

/-! The rectangle overlap tests force the physical vacuum to be
strictly positive. Only the self-dual order and the actual
nonnegative angular indicators enter the argument. -/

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

namespace Gibbs

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Split (Mask)
open Disk.Cone (Realizes Member Separates)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {P : Fiber} {F : Frame P (u : Filter ι)}

open Disk.Cone (Tests Reads)
open CenterPlane (observed)
open Cross.Plane (value)
open Split (Total)

variable [CompleteSpace P.E] {R : (ι → State) → P.E → Prop}
  {e : ∀ i, Rectangle (d i)} {o x y : P.E}

open Split (Light light_origin)
open Mixing (PositivePlane)
open CenterPlane (observed_le)

theorem constant : ⇑(Cross.Plane.embed origin) =ᵐ[vacuum] fun _ => (1:ℝ) := by
  refine ((Cross.Plane.agrees origin).trans (projected 1)).trans ?_
  exact Filter.EventuallyEq.of_eq (condExp_const (μ := vacuum) (observed_le 2 (plane 0)) 1)

theorem light_restrict {s : Set (SpinConfiguration 2)}
    (hs : MeasurableSet[observed 2 (plane 0)] s) :
    Light (restrict hs origin) ∧ Light (origin - restrict hs origin) := by
  let x := Cross.Plane.embed origin
  let y := Cross.Plane.embed (restrict hs origin)
  have he : ⇑y =ᵐ[vacuum] s.indicator x := Disk.Cone.part_ae (observed_le _ _ _ hs) _
  refine ⟨?_,?_⟩
  · filter_upwards [he,constant] with σ hσ hx
    change (0:ℝ) ≤ y σ
    rw [hσ]
    change x σ = 1 at hx
    by_cases hm : σ ∈ s <;> simp [hm,hx]
  unfold Light
  rw [map_sub]
  filter_upwards [he,constant,Lp.coeFn_sub x y] with σ hσ hx hh
  change (0:ℝ) ≤ (x-y) σ
  rw [hh,Pi.sub_apply,hσ]
  change x σ = 1 at hx
  by_cases hm : σ ∈ s <;> simp [hm,hx]

theorem Separating.vacuum {χ : P.Charge} (hs : Separating R u o d)
    (ht : Tests F R) (ho : R (fun _ => origin) o)
    (hp : PositivePlane F) (hc : Mixing.Order P χ) : Separates P o := by
  intro z hz he
  refine hs z fun e y hy => ?_
  have ha := hy.2.realizes (fun i => (e i).both_observed) ht ho
  have hb := (ht.realizes _ _ ho).add (ha.scale (-1))
  have hn (b : State) : (-1:ℝ) • b = -b := neg_one_smul ℝ b
  simp only [hn,neg_one_smul,← sub_eq_add_neg] at hb
  have hy' := ha.positive hp hc (.of_forall fun i => (light_restrict (e i).both_observed).1)
  have hb' := hb.positive hp hc (.of_forall fun i => (light_restrict (e i).both_observed).2)
  have ht' := (hc.dual _).mp hz _ hb'
  rw [inner_sub_right,he,zero_sub,neg_nonneg] at ht'
  rw [real_inner_comm]
  exact le_antisymm ht' ((hc.dual _).mp hz _ hy')

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
