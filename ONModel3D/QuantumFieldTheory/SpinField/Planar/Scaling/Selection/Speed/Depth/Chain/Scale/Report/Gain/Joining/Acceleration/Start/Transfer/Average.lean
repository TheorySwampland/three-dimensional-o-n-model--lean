module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Average

/-! Only the integrable region is used for a bounded geometric average. On admissible input the restriction leaves the density unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

variable {g : P × Q → ℝ} {μ : Measure Q} [SFinite μ]

def average (μ : Measure Q) [SFinite μ] (g : P × Q → ℝ) (hg : Measurable g)
    (hK : 0 ≤ K) : Map P (P × Q) :=
  fiber μ (fairKernel μ g (fun _ => 1) K) (measurable_fairKernel hg measurable_const) hK
    (fairKernel_integrable hg) (fairKernel_bound hg hK (fun _ => one_pos))

theorem average_normal (hg : Measurable g) (hK : 0 ≤ K) :
    Normal (average μ g hg hK) :=
  normal_fiber (measurable_fairKernel hg measurable_const) hK
    (fairKernel_integrable hg) (fairKernel_bound hg hK (fun _ => one_pos))

theorem average_exact (hg : Measurable g) {x : P} (h : Fair μ g (fun _ => 1) K x)
    (hK : 0 ≤ K) (f : Table.Map (P × Q)) :
    average μ g hg hK f x = ∫ y, g (x,y) * f (x,y) ∂μ := by
  change (∫ y, fairKernel μ g (fun _ => 1) K (x,y) * f (x,y) ∂μ) = _
  simp only [fairKernel,ite_eq_left h,div_one]

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
