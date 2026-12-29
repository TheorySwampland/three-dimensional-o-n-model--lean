module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Product

/-! Passing a two-order coefficient estimate to the weak whole-plane row action. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Assembly

open Filter MeasureTheory UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Loop.Time.Light
open Plane (Whole step)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure Config}

set_option maxHeartbeats 900000 in
/-- A common bound on both-order coefficient differences of fixed-depth
contractions passes to the weak row limit. -/
theorem row_bound (hν : IsFreeBoundaryState betaChi ν) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {B : Finset Sweep.Site}
    {X : Ultra.operators Wave.Layer} {n : ℕ} (hX : Plane.rowOn W X n B)
    (h1 : ∀ p, ‖X.val p‖ ≤ 1) {L : Whole ν →L[ℂ] Whole ν} {l r u : ℕ}
    {x y : Whole ν} {R : ℝ}
    (h : ∀ T, Edge.Fixed hν B 1 T →
      ‖Gap.coefficient (step hν) L T l r u x y - Gap.coefficient (step hν) T L l r u x y‖ ≤ R) :
    ‖Gap.coefficient (step hν) L (Edge.rowWeak ν W n X) l r u x y -
      Gap.coefficient (step hν) (Edge.rowWeak ν W n X) L l r u x y‖ ≤ R := by
  obtain ⟨T, hT, htrunc⟩ := Edge.truncations hν hW hX h1
  have hw := Edge.truncated_weak hν hW h1 htrunc (fun d => Edge.Fixed.bound hν (hT d))
  let A := step hν
  have hLT := hw ((A ^ r).adjoint (L.adjoint ((A ^ l) x))) ((A ^ u) y)
  simp only [ContinuousLinearMap.adjoint_inner_left] at hLT
  have hTL := hw ((A ^ l) x) ((A ^ r) (L ((A ^ u) y)))
  have hdiff : Tendsto (fun d => ‖Gap.coefficient A L (T d) l r u x y -
      Gap.coefficient A (T d) L l r u x y‖) atTop
      (𝓝 ‖Gap.coefficient A L (Edge.rowWeak ν W n X) l r u x y -
        Gap.coefficient A (Edge.rowWeak ν W n X) L l r u x y‖) :=
    (hLT.sub hTL).norm
  exact le_of_tendsto hdiff (.of_forall fun d => h (T d) (hT d))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Assembly
end
