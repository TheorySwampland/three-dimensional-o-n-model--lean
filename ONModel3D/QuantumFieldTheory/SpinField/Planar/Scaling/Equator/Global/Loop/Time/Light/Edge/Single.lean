module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Smooth

/-! # Approximation in the weak matrix elements of each bounded reading -/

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

theorem bound_product {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S T : H →L[ℂ] H} (hS : ‖S‖ ≤ K) (hT : ‖T‖ ≤ J) : ‖S*T‖ ≤ K*J :=
  (norm_mul_le _ _).trans (mul_le_mul hS hT (norm_nonneg _) ((norm_nonneg _).trans hS))

def chain (Y X : operators Wave.Layer) : operators Wave.Layer :=
  ⟨fun p => Y.val p * X.val p,by
    obtain ⟨K,hK⟩ := X.property
    obtain ⟨J,hJ⟩ := Y.property
    exact ⟨J*K,fun p => bound_product (hJ p) (hK p)⟩⟩

theorem chain_inner (ν : ProbabilityMeasure Config) (W : Ultrafilter (ℕ × ℕ)) (i : ℕ)
    (Y X : operators Wave.Layer) (x y : Whole ν) :
    Tendsto (fun q : ℕ × ℕ => ⟪restrict ν (i,q) x,
      Y.val (i,q) (X.val (i,q) (restrict ν (i,q) y))⟫_ℂ) W (𝓝 ⟪x,rowWeak ν W i (chain Y X) y⟫_ℂ) :=
  rowWeak_inner ν W i (chain Y X) x y

set_option maxHeartbeats 560000 in
theorem single_error (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hK : ∀ p, ‖X.val p‖ ≤ K)
    (N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (hN : ∀ q, ‖N q‖ ≤ K)
    (h : ∀ᶠ q in W, Reduced B d (i,q) K (X.val (i,q)) (Coarse.act (block d B) (N q) (i,q)))
    (T : Whole ν →L[ℂ] Whole ν)
    (hT : ∀ x : Whole ν, Tendsto (fun q => ‖Coarse.act (block d B) (N q) (i,q)
      (restrict ν (i,q) x) - restrict ν (i,q) (T x)‖) W (𝓝 0))
    (z : Row s) (w : Row t) (hs : ∀ i ∈ s, i.2 < d) (ht : ∀ i ∈ t, i.2 < d) :
    ‖⟪atom ν z,rowWeak ν W i X (atom ν w)⟫_ℂ -
      ⟪atom ν z,T (atom ν w)⟫_ℂ‖ ≤ 4*K*budget B d := by
  have h₁ := cylinder_limit hν hW i (fun q => X.val (i,q)) (fun q => hK (i,q)) z w
    (rowWeak_inner ν W i X (atom ν z) (atom ν w))
  have h₂ := cylinder_limit hν hW i (fun q => Coarse.act (block d B) (N q) (i,q))
    (fun q => (Coarse.act_bound (N q) (i,q)).trans (hN q)) z w
    (row_act_inner hν hW i N T hT (atom ν z) (atom ν w))
  apply le_of_tendsto (h₁.sub h₂).norm
  filter_upwards [h,eventually_bits hW s i,eventually_bits hW t i] with q hq h₃ h₄
  have he := hq _ _ 1 1 (smooth_cylinder h₃ z hs) (smooth_cylinder h₄ w ht)
  simpa only [mul_one] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
