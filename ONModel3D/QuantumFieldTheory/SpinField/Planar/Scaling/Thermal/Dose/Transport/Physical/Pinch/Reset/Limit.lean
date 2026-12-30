module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Reset.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Reset.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Reset.Cost
import Mathlib.Tactic.Positivity

/-! A reset inside a smaller disk nearly fixes the vacuum. It and every local square
sandwiched with it have nonnegative kernels inside the prescribed disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra (Space operator vector operators)
open Equator.Loop.Time.Light.Plane (InRect)
open Equator.Rigid.Special.Axis.Purity.Insert (portion portion_fit portion_ball)
open Equator.Plane (data sample)

variable {U : Filter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}

private theorem near {Y B : Patch} (hy : ∀ p, Y.bits p ⊆ B.bits p) (hb : ∀ p, B.bits p ⊆ Patch.total p)
    {δ : ℝ} (hδ : 0 < δ) (hp : ∀ᶠ p in V, price Y B p ≤ δ ^ 2) :
    ‖vector V Wave.state - operator V (rows hy hb) (vector V Wave.state)‖ ≤ δ := by
  rw [Ultra.operator_vector,← map_sub]
  refine le_of_tendsto (Ultra.norm_vector V _) ?_
  filter_upwards [hp] with p h
  change ‖Wave.state.val p - row p hy hb (Wave.state.val p)‖ ≤ δ
  exact (sq_le_sq₀ (norm_nonneg _) hδ.le).mp
    ((reset_cost (data (sample p.2.1)) ((hy p).trans (hb p)) (ring_fit B Y hb p)
      (Y.disjoint_bits B p)).trans h)

/-- The physical vacuum is approximated in the ambient space, before any compression. -/
theorem screen {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Index) ≤ Equator.Loop.Time.Light.mesh U) (ht : Tendsto t U atTop)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ s, 0 < s ∧ ∃ (B : Patch) (P : Space V Wave.Layer →L[ℂ] Space V Wave.Layer),
      InRect V t (Metric.ball 0 r) B ∧ IsStarProjection P ∧ Kernel V B P ∧
      ‖vector V Wave.state - P (vector V Wave.state)‖ ≤ δ ∧
      ∀ X : operators Wave.Layer, Wave.On V (portion t (Metric.ball 0 s)) X →
        (∀ p, ‖X.val p‖ ≤ 1) → Kernel V B (star (operator V X * P) * (operator V X * P)) := by
  have hr' : 0 < r / 4 := by positivity
  obtain ⟨s,hs,hle,hp⟩ := screen_price hν ht hr' (pow_pos hδ 2)
  let Y := portion t (Metric.ball 0 s)
  let B := portion t (Metric.ball 0 (r / 4))
  have hy (p : Index) : Y.bits p ⊆ B.bits p := Equator.Plane.block_mono le_rfl (portion_mono t hle _ _)
  have hb (p : Index) : B.bits p ⊆ Patch.total p := portion_fit _ _ p
  refine ⟨s,hs,B,operator V (rows hy hb),?_,projection hy hb V,kernel hy hb V,
    near hy hb hδ (hp.filter_mono hv),fun _ hx hn => square_kernel hy hb V hx hn⟩
  have hi := portion_ball V t hr'
  rwa [mul_div_cancel₀ r (by norm_num : (4:ℝ) ≠ 0)] at hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch
end
