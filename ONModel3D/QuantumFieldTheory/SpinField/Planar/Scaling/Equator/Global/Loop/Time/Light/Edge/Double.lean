module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Single

/-! # Digit reduction commutes with the weak limit of a joint exterior reading -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

open scoped Matrix.Norms.L2Operator
open Ultra

attribute [local irreducible] restrict sampleAtom

variable {W : Ultrafilter (ℕ × ℕ)} {B : Finset Sweep.Site} {i : ℕ}
  {s t : Finset Bit} {X Y : operators Wave.Layer} {K J : ℝ} {d : ℕ}

private theorem product_star {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x y : H) (F G : H →L[ℂ] H) :
    ⟪x,(F * G) y⟫_ℂ = ⟪star F x,G y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  rfl

set_option maxHeartbeats 760000 in
theorem double_error (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hY : rowOutside W Y i B) (hJ : ∀ p, ‖Y.val p‖ ≤ J)
    (hK : ∀ p, ‖X.val p‖ ≤ K)
    (N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (hN : ∀ q, ‖N q‖ ≤ K)
    (h : ∀ᶠ q in W, Reduced B d (i,q) K (X.val (i,q)) (Coarse.act (block d B) (N q) (i,q)))
    (T : Whole ν →L[ℂ] Whole ν)
    (hT : ∀ x : Whole ν, Tendsto (fun q => ‖Coarse.act (block d B) (N q) (i,q)
      (restrict ν (i,q) x) - restrict ν (i,q) (T x)‖) W (𝓝 0))
    (z : Row s) (w : Row t) (hs : ∀ i ∈ s, i.2 < d) (ht : ∀ i ∈ t, i.2 < d) :
    ‖⟪atom ν z,rowWeak ν W i (chain Y X) (atom ν w)⟫_ℂ -
      ⟪atom ν z,rowWeak ν W i Y (T (atom ν w))⟫_ℂ‖ ≤ 4*K*J*budget B d := by
  have h₁ := cylinder_limit hν hW i (fun q => Y.val (i,q) * X.val (i,q))
    (fun q => bound_product (hJ (i,q)) (hK (i,q))) z w
    (chain_inner ν W i Y X (atom ν z) (atom ν w))
  have h₂ := cylinder_limit hν hW i
    (fun q => Y.val (i,q) * Coarse.act (block d B) (N q) (i,q))
    (fun q => bound_product (hJ (i,q)) ((Coarse.act_bound (N q) (i,q)).trans (hN q))) z w
    (rowWeak_act ν W i Y N T hT (atom ν z) (atom ν w))
  apply le_of_tendsto (h₁.sub h₂).norm
  have hj : ∀ p, ‖(Recover.dagger Y).val p‖ ≤ J := fun p => (norm_star _).trans_le (hJ p)
  filter_upwards [h,eventually_bits hW s i,eventually_bits hW t i,
    rowOutside_smooth (rowOutside_dagger hY) hj] with q hq h₃ h₄ h₅
  have hu := h₅ d _ 1 (smooth_cylinder h₃ z hs)
  have he := hq _ _ (J*1) 1 hu (smooth_cylinder h₄ w ht)
  simp only [mul_one] at he
  simp only [product_star]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
