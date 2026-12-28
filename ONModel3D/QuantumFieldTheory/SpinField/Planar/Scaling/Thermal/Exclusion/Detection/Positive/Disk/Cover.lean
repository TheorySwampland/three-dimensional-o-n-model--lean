module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Generate

/-! Vacuum compression follows from positive-reference cyclicity
and angular generation on the vacuum itself. -/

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

theorem Represents.covers
    (hx : Represents F S (fun i => (column (S i)).reference (hd i)))
    (hp : Invariant F S hd)
    (hc : Collar.Cyclic (u : Filter ι)
      (fun i => Cross.Plane.embed ((column (S i)).reference (hd i)))
      (fun _ => Cross.Plane.embed origin)) : Covers F S hd := by
  intro ε he
  obtain ⟨C,hC⟩ := hc ((ε/3)^2) (by positivity)
  let K := max C 1
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let δ := (ε/3) / K
  have hd' : 0 < δ := by unfold δ; positivity
  have ha : 0 < K + δ⁻¹ := by positivity
  obtain ⟨m,b,hm,hb⟩ := hx ((ε/3)/(K+δ⁻¹)) (by positivity)
  refine ⟨m,δ⁻¹,b,by positivity,?_,hp.reduces hm⟩
  filter_upwards [hb,hC] with i hi hv
  let v := (column (S i)).reference (hd i)
  obtain ⟨U,hU⟩ := hi
  obtain ⟨z,h₁,h₂⟩ := hv
  have hy : ∀ᵐ σ ∂vacuum, ‖z σ‖ ≤ K * ‖Cross.Plane.embed v σ‖ := by
    filter_upwards [h₂] with σ hσ
    exact hσ.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  refine (b i).near_of_blend (hd i) (U := fun j => invert hd' (U j))
    (by positivity) (fun j => invert_bound hd' _) (((b i).reverse U v hk.le hd' hy).trans ?_)
  have h₃ := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ ε/3 by positivity)).mp h₁
  have h₄ := (le_div_iff₀ ha).mp hU
  have h₅ : K*δ = ε/3 := mul_div_cancel₀ _ hk.ne'
  change dist v _ * _ ≤ _ at h₄
  linarith only [h₃,h₄,h₅]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
