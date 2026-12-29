module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Flow
public import UniqueCFT.Entropy.Inner.Radial.Symmetry

/-! The change in root cost at a polygon arc and its reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M q t D : ℝ}

def drop (S : Finset Sweep.Site → ℝ) (n : ℕ) (q t θ : ℝ) :=
  rootMean S (exp t) -
    rootCost S (rounded n (side n q (exp t)) (exp t)) (capPoint (exp t) 0 θ)

theorem integrable_drop (hs : StripEntropy S M) (n : ℕ) (q t a : ℝ) :
    IntegrableOn (drop S n q t) (Ioo 0 a) :=
  (integrableOn_const measure_Ioo_lt_top.ne).sub
    (integrable_root_arc hs.site (open_rounded _ _ _).measurableSet _ _)

theorem drop_reflect (hf : FlipInvariant S) (n : ℕ) (q t θ : ℝ) :
    drop S n q t (turn n - θ) = drop S n q t θ := by
  rw [drop, drop, rootCost_arc_reflect hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
