module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Heat

/-! # Physical vectors prepared by positive heat and supported readings -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config} {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}

/-- Preparations start in the vacuum and apply positive heat, optionally after each local reading. -/
inductive Prepared (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t U atTop) : Hilbert hν hv ht → Prop where
  | vacuum : Prepared hν hv ht (origin hν hv ht)
  | delay {x : Hilbert hν hv ht} (hx : Prepared hν hv ht x) {s : ℝ} (hs : 0 < s) :
      Prepared hν hv ht (time hν hv ht ((s : ℂ) * Complex.I) x)
  | insert {x : Hilbert hν hv ht} (hx : Prepared hν hv ht x) {s : ℝ} (hs : 0 < s)
      {P : Patch} {X : Ultra.operators Wave.Layer} (hP : Framed V t P) (hX : Wave.On V P X) :
      Prepared hν hv ht (time hν hv ht ((s : ℂ) * Complex.I) (observe hν hv ht X x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
