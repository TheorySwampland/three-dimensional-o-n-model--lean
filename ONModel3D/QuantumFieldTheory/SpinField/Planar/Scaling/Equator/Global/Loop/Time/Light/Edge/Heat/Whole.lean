module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Heat.Displaced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Product

/-! # Fixed-row displaced limits for separated readings -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Heat

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy Ultra
open Frequency Light.Plane
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

attribute [local irreducible] Light.Plane.restrict

variable {ν : ProbabilityMeasure Config} {W : Ultrafilter (ℕ × ℕ)} {i : ℕ}
  {B : Finset Sweep.Site} {X Y : operators Wave.Layer}

/-- Both adjacent products of a separated pair have the required whole-plane limits. -/
theorem whole_limit (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hY : rowOutside W Y i B)
    (x y : Whole ν) (odd : Bool) (m L : ℕ) :
    Tendsto (fun q : ℕ × ℕ => ⟪restrict ν (i, q) x,
      displaced (transfer (step hν) (i, q)) (X.val (i, q)) (Y.val (i, q)) odd m L
        (restrict ν (i, q) y)⟫_ℂ) W
      (𝓝 ⟪x, displaced (step hν) (rowWeak ν W i X) (rowWeak ν W i Y) odd m L y⟫_ℂ) := by
  refine displaced_limit hν hW hX Y ?_ ?_ x y odd m L
  · intro a b
    simpa only [row_chain_reverse hν hW hX hY, mul_apply_eq_comp] using chain_inner ν W i X Y a b
  · intro a b
    simpa only [row_chain hν hW hX hY, mul_apply_eq_comp] using chain_inner ν W i Y X a b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Heat
end
