module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Truncate
import Mathlib.Tactic.Choose

/-! The centered estimate for a finite number of digits passes to a full
row by testing the weak limit on the heated vector and on the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane (Bit data sample block)
open Equator.Plane.Bridge (Config Row area hit)
open Recovery.Plane.Sheet.Mirror
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {W : Ultrafilter (ℕ × ℕ)}

local notation "Ω" => UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure

theorem row (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ R n : ℕ, 10*r ≤ R → 16*R ≤ 2*n →
      ∀ (X : Ultra.operators Wave.Layer) (i : ℕ) (B : Finset UniqueCFT.Entropy.Sweep.Site),
      BrightRow W X i B → (∀ p, ‖X.val p‖ ≤ 1) →
      (∀ d, neighborhood (area (block d B)) ⊆ box r) →
      ∀ x : Whole ν, ‖error (Edge.rowWeak ν W i X) ((step hν ^ n) x)‖ ≤
        C * Real.sqrt ((r:ℝ)/R) * ‖x‖ ^ 2 := by
  obtain ⟨C,hC,hc⟩ := fixed hν
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with r hr R n hR hn X i B hX hK hB x
  choose M hM hm ht using truncate hν hW hX hK
  let T (d : ℕ) := Edge.digit hν (block d B) (M d)
  have hb (d : ℕ) : ‖T d‖ ≤ 1 := (Edge.digit_bound hν _ _).trans (hM d)
  have hw := Edge.truncated_weak hν hW hK ht hb
  let y := (step hν ^ n) x
  have hl : Tendsto (fun d => error (T d) y) atTop (𝓝 (error (Edge.rowWeak ν W i X) y)) :=
    (hw y y).sub ((hw Ω Ω).mul_const ⟪y,y⟫_ℂ)
  exact le_of_tendsto hl.norm (.of_forall fun d => hr R n hR hn _ (hB d) (M d) (hm d) (hM d) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade
end
