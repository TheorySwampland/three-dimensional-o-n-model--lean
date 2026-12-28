module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Measure

/-! A single normalized probe in a chart of fixed magnification. Its
initial norm does not depend on the exterior points or their widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology ContDiff RealInnerProductSpace NNReal

open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ q r t : ℝ} {n : ℕ} {x : Point 2}
    {y : Config 2 n}

def probe (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A : Tensor)
    (I : List (Fin 3)) (q t : ℝ) : Space G Δ :=
  jet I (splitPacket G Δ B A (q * t)) 0

theorem probe_nil (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A : Tensor)
    (hq : 0 < q) (ht : 0 < t) (ht' : q * t < 1) :
    probe G Δ B A [] q t = Shear.splitState G Δ B (q * t) A :=
  splitPacket_zero G Δ B A (mul_pos hq ht) ht'

theorem probe_norm (hc : G.IsConformal (fun _ => Δ)) (B : ℝ) (A : Tensor)
    (hq : 0 < q) (ht : 0 < t) (ht' : q * t < 1) :
    ‖probe G Δ B A [] q t‖ = Real.sqrt (profile G Δ B A A ((q * t)^2)) := by
  rw [probe_nil G Δ B A hq ht ht', sq, ← Shear.inner_splitState hc
    (mul_pos hq ht) ht' (mul_pos hq ht) ht', real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem measure_probe (hc : G.IsConformal (fun _ => Δ)) (hq : 0 < q)
    (ht : 0 < t) (ht' : q * t < 1)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (magnify q (x,y) i)) :
    splitStress G Δ B t A x (.inl ∘ l) y =
      measure G Δ l q x y (probe G Δ B A [] q t) := by
  rw [probe_nil G Δ B A hq ht ht', measure_splitState hc hq ht ht' A B l hy hd]

theorem Propagates.rescale {a : ℝ} {u : ℝ → Space G Δ}
    (h : Propagates G Δ a (q*r) u) (hq : 0 < q) (hr : 0 < r) :
    Propagates G Δ a r (fun s => u (q*s)) := by
  obtain ⟨C,hC⟩ := h.bounded
  refine ⟨hr, ?_, C, (tendsto_width hq).eventually hC⟩
  intro t ht
  simpa only [mul_left_comm t q] using h.scale t ht

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem split_family (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (A : Tensor) :
    RadialFamily (magneticExtension K) Δ 3 1 (splitPacket (magneticExtension K) Δ B A) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l p _ => congrFun (magneticExtension_spin K n l) p) hc
  exact splitPacket_family hc hb (Shear.strong_of_scaling hν hS h A B)

theorem stress_mode (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (A : Tensor) :
    Mode (magneticExtension K) Δ 3 (Shear.stressState (magneticExtension K) Δ B A) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l p _ => congrFun (magneticExtension_spin K n l) p) hc
  exact split_mode hc hb (Shear.strong_of_scaling hν hS h A B)

theorem probe_propagates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (A : Tensor) (I : List (Fin 3))
    (hq : 0 < q) (hr : 0 < r) (hqr : q * r < 1) :
    Propagates (magneticExtension K) Δ (3 + I.length) r (probe (magneticExtension K) Δ B A I q) :=
  ((split_family hν hS h B A).propagates I (mul_pos hq hr) hqr).rescale hq hr

theorem probe_nil_propagates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (A : Tensor)
    (hq : 0 < q) (hr : 0 < r) (hqr : q * r < 1) :
    Propagates (magneticExtension K) Δ 3 r (probe (magneticExtension K) Δ B A [] q) := by
  simpa only [List.length_nil, Nat.cast_zero, add_zero] using
    probe_propagates hν hS h B A [] hq hr hqr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
