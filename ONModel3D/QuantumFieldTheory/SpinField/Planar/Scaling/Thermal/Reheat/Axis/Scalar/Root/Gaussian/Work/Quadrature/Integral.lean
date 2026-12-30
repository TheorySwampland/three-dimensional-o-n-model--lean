module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Quadrature.Point

/-! Integrate moving thermal work uniformly in the root position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open QFTInfra.Foundation
open Stress (position)
open Design (fraction fraction_pos fraction_le fraction_bound)

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {d : Design}
    {η c C r D : ℝ} {l : Fin m → Fin 2} {q : Sequence S Q}
open Collision (cell rounded)
open Selection.Network.Eliminate.Origin.Cap.Traction (Steady Room)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential pairing velocity)

variable (u : Diagonal q d l r D) {f : Fin m → RealTest} {v : Config 2 m} {P : Potential}

/-- A single integrable bound for arbitrary moving roots. -/
theorem dominated (hF : Motion.Regular (d.limitTensor S Q))
    (hf : Steady f v P) (hr : Room f v P r D) :
    ∃ H : Config 2 m → ℝ, Integrable H ∧
      ∀ᶠ k in atTop, ∀ a y, ‖u.integrand hf.compact P k a y‖ ≤ H y := by
  obtain ⟨C,hC,hb⟩ := u.bounded hF hf.compact hr
  let L : Set (Config 2 m) := Metric.closedBall 0 (D+2)
  have hi : Integrable (L.indicator (fun _ => C)) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine ⟨_,hi,?_⟩
  filter_upwards [hb,u.support hf.compact hr] with k hk hs a y
  by_cases hy : y ∈ L
  · rw [Set.indicator_of_mem hy,Real.norm_eq_abs]
    exact hk a y
  have he : u.tests hf.compact k y = 0 := Classical.byContradiction fun hn => hy (hs y hn)
  rw [integrand,he,mul_zero,norm_zero,Set.indicator_of_notMem hy]

def measured (hf : ∀ i, HasCompactSupport ⇑(f i)) (P : Potential) (k : ℕ) (a : Site) :=
  ∫ y : Config 2 m, u.integrand hf P k a y

theorem measured_zero {k : ℕ} {a : Site} (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hx : ¬Active P (position (u.spacing k) a)) : u.measured hf P k a = 0 := by
  rw [measured,u.vanishes hx hf]
  exact integral_zero _ _

theorem measured_bound (hF : Motion.Regular (d.limitTensor S Q)) (hf : Steady f v P)
    (hr : Room f v P r D) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ a, ‖u.measured hf.compact P k a‖ ≤ C := by
  obtain ⟨H,hH,h⟩ := u.dominated hF hf hr
  exact ⟨∫ y, H y,h.mono fun _ hk a => norm_integral_le_of_norm_le hH
    (.of_forall (hk a))⟩

theorem measured_limit (hS : IsRawField S) (hF : Motion.Regular (d.limitTensor S Q))
    (hf : Steady f v P) (hr : Room f v P r D)
    {x : Point 2} {a : ℕ → Site} (ha : Tendsto (fun k => position (u.spacing k) (a k)) atTop (𝓝 x)) :
    Tendsto (fun k => u.measured hf.compact P k (a k)) atTop
      (𝓝 (Motion.mixed (d.limitTensor S Q) l (Selection.Network.Eliminate.Origin.Cap.Traction.current P) f x)) := by
  obtain ⟨H,hH,h⟩ := u.dominated hF hf hr
  have hm : ∀ᶠ k in atTop, AEStronglyMeasurable (u.integrand hf.compact P k (a k)) volume :=
    u.spacing_le.mono fun k hk => (u.at_cell hS hf.compact P hk (a k)).1.aestronglyMeasurable
  exact tendsto_integral_filter_of_dominated_convergence H hm
    (h.mono fun k hk => .of_forall (hk (a k))) hH (.of_forall (u.pointwise hF hf hr ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal
end
