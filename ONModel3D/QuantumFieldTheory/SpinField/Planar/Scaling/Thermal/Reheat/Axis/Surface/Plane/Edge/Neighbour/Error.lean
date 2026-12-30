module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Neighbour.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Double

/-! A high-digit truncation costs the same summable tail with or
without a bounded exterior factor in the cylinder pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Plane (rowOn atom)
open Light.Edge (Reduced eventually_row eventually_bits rowOutside rowOutside_dagger
  rowOutside_smooth rowOutside_commute rowOn_dagger chain dagger_chain bound_product
  budget tendsto_budget avoid row_reduced)
open Ultra
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] restrict sampleAtom

variable {W : Ultrafilter (ℕ × ℕ)} {B : Finset Sweep.Site} {i : ℕ}
  {s t : Finset Bit} {X Y : operators Wave.Layer} {K J : ℝ} {d : ℕ}

open Light.Edge (product_star)

set_option maxHeartbeats 560000 in
theorem single_error (β : Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hK : ∀ p, ‖X.val p‖ ≤ K)
    (N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (hN : ∀ q, ‖N q‖ ≤ K)
    (h : ∀ᶠ q in W, Reduced B d (i,q) K (X.val (i,q)) (Light.Edge.Coarse.act (block d B) (N q) (i,q)))
    (T : Whole β →L[ℂ] Whole β)
    (hT : ∀ x : Whole β, Tendsto (fun q => ‖Light.Edge.Coarse.act (block d B) (N q) (i,q)
      (restrict β (i,q) x) - restrict β (i,q) (T x)‖) W (𝓝 0))
    (z : Row s) (w : Row t) (hs : ∀ i ∈ s, i.2 < d) (ht : ∀ i ∈ t, i.2 < d) :
    ‖⟪atom (XY.freeState β) z,rowWeak β W i X (atom (XY.freeState β) w)⟫_ℂ -
      ⟪atom (XY.freeState β) z,T (atom (XY.freeState β) w)⟫_ℂ‖ ≤ 4*K*budget B d := by
  have h₁ := cylinder_limit β hW i (fun q => X.val (i,q)) (fun q => hK (i,q)) z w
    (rowWeak_inner β W i X (atom (XY.freeState β) z) (atom (XY.freeState β) w))
  have h₂ := cylinder_limit β hW i (fun q => Light.Edge.Coarse.act (block d B) (N q) (i,q))
    (fun q => (Light.Edge.Coarse.act_bound (N q) (i,q)).trans (hN q)) z w
    (row_act_inner β hW i N T hT (atom (XY.freeState β) z) (atom (XY.freeState β) w))
  apply le_of_tendsto (h₁.sub h₂).norm
  filter_upwards [h,eventually_bits hW s i,eventually_bits hW t i] with q hq h₃ h₄
  have he := hq _ _ 1 1 (smooth_cylinder β h₃ z hs) (smooth_cylinder β h₄ w ht)
  simpa only [mul_one] using he

set_option maxHeartbeats 760000 in
theorem double_error (β : Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hY : rowOutside W Y i B) (hJ : ∀ p, ‖Y.val p‖ ≤ J)
    (hK : ∀ p, ‖X.val p‖ ≤ K)
    (N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (hN : ∀ q, ‖N q‖ ≤ K)
    (h : ∀ᶠ q in W, Reduced B d (i,q) K (X.val (i,q)) (Light.Edge.Coarse.act (block d B) (N q) (i,q)))
    (T : Whole β →L[ℂ] Whole β)
    (hT : ∀ x : Whole β, Tendsto (fun q => ‖Light.Edge.Coarse.act (block d B) (N q) (i,q)
      (restrict β (i,q) x) - restrict β (i,q) (T x)‖) W (𝓝 0))
    (z : Row s) (w : Row t) (hs : ∀ i ∈ s, i.2 < d) (ht : ∀ i ∈ t, i.2 < d) :
    ‖⟪atom (XY.freeState β) z,rowWeak β W i (chain Y X) (atom (XY.freeState β) w)⟫_ℂ -
      ⟪atom (XY.freeState β) z,rowWeak β W i Y (T (atom (XY.freeState β) w))⟫_ℂ‖ ≤ 4*K*J*budget B d := by
  have h₁ := cylinder_limit β hW i (fun q => Y.val (i,q) * X.val (i,q))
    (fun q => bound_product (hJ (i,q)) (hK (i,q))) z w
    (chain_inner β W i Y X (atom (XY.freeState β) z) (atom (XY.freeState β) w))
  have h₂ := cylinder_limit β hW i
    (fun q => Y.val (i,q) * Light.Edge.Coarse.act (block d B) (N q) (i,q))
    (fun q => bound_product (hJ (i,q)) ((Light.Edge.Coarse.act_bound (N q) (i,q)).trans (hN q))) z w
    (rowWeak_act β W i Y N T hT (atom (XY.freeState β) z) (atom (XY.freeState β) w))
  apply le_of_tendsto (h₁.sub h₂).norm
  have hj : ∀ p, ‖(Recover.dagger Y).val p‖ ≤ J := fun p => (norm_star _).trans_le (hJ p)
  filter_upwards [h,eventually_bits hW s i,eventually_bits hW t i,
    rowOutside_smooth (rowOutside_dagger hY) hj] with q hq h₃ h₄ h₅
  have hu := h₅ d _ 1 (smooth_cylinder β h₃ z hs)
  have he := hq _ _ (J*1) 1 hu (smooth_cylinder β h₄ w ht)
  simp only [mul_one] at he
  simp only [product_star]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
