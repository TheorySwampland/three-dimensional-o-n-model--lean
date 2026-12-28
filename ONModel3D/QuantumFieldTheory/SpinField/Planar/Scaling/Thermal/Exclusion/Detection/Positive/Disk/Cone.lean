module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Contiguous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Weak

/-! A nonnegative lattice reading orthogonal to one strictly
positive reference has zero weak physical projection. -/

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
open Mixing (PositivePlane Projection)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {χ : P.Charge}
  {C : Frame P l} {V W : ι → Space} {x y : P.E} {B : ℝ}

def Separates (P : Fiber) (r : P.E) : Prop :=
  ∀ z ∈ P.positive, ⟪z,r⟫_ℝ = 0 → z = 0

theorem pair_nonneg {v w : Space} (hv : 0 ≤ᵐ[vacuum] ⇑v) (hw : 0 ≤ᵐ[vacuum] ⇑w) :
    0 ≤ ⟪v,w⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hv,hw] with σ hσ hσ'
  rw [Real.inner_apply]
  exact mul_nonneg hσ hσ'

theorem evaluate (hp : Projection C V y) (hb : ∀ᶠ i in l, ‖V i‖ ≤ B)
    (hw : Tendsto (fun i => dist (W i) (C.lift i x)) l (𝓝 0)) :
    Tendsto (fun i => ⟪V i,W i⟫_ℝ) l (𝓝 ⟪y,x⟫_ℝ) := by
  refine (hp x).congr_dist ?_
  have ht := hw.const_mul B
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hb] with i hi
  rw [dist_comm,Real.dist_eq,← inner_sub_right,dist_eq_norm]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

theorem positive [l.NeBot] (hc : PositivePlane C) (ho : Mixing.Order P χ)
    (hp : Projection C V y) (hb : ∀ᶠ i in l, ‖V i‖ ≤ B)
    (hv : ∀ᶠ i in l, 0 ≤ᵐ[vacuum] ⇑(V i)) : y ∈ P.positive := by
  refine (ho.dual _).mpr fun z hz => ?_
  obtain ⟨W,hW,ht⟩ := hc _ hz
  refine ge_of_tendsto (evaluate hp hb ht) ?_
  filter_upwards [hv,hW] with i hi hj
  exact pair_nonneg hi hj

variable {u : Ultrafilter ι} {F : Frame P (u : Filter ι)} {r : P.E}

theorem vanishes [CompleteSpace P.E] (hc : PositivePlane F) (ho : Mixing.Order P χ)
    (hr : Separates P r)
    (hw : Tendsto (fun i => dist (W i) (F.lift i r)) (u : Filter ι) (𝓝 0))
    (hB : 0 ≤ B) (hb : ∀ᶠ i in u, ‖V i‖ ≤ B)
    (hv : ∀ᶠ i in u, 0 ≤ᵐ[vacuum] ⇑(V i))
    (he : Tendsto (fun i => ⟪V i,W i⟫_ℝ) (u : Filter ι) (𝓝 0)) :
    Projection F V 0 := by
  obtain ⟨y,_,hy⟩ := Mixing.project F hB hb
  have hz := hr y (positive hc ho hy hb hv)
    (tendsto_nhds_unique (evaluate hy hb hw) he)
  rwa [← hz]

end Cone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
