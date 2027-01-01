module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Depth

/-! The terminal insertion on a clear sphere is an analytic normal operator. Both terms have the same discount before integration over length. -/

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

theorem smul_normal {D : Map P Q} {k : ℝ} (hD : Normal D) : Normal (k • D) := by
  intro x
  rw [map_smul]
  exact (normal Q).smul_mem k (hD x)

abbrev Vector (F : Frame κ) := Fin F.ends.count → ℝ

def terminal (F : Frame κ) (T : Tuning κ) (K : ℝ) (j : Bool) (hc : 1 ≤ c)
    (z : Table.Map Words) (d : Vector F) : Kernel :=
  (lengths Place).comp ((discount hc).comp
    (∑ i, d i • depth F T K j i z))

variable (F : Frame κ) (T : Tuning κ) (K : ℝ) (j : Bool) (hc : 1 ≤ c)

theorem terminal_normal (z : Table.Map Words) (d : Vector F) :
    Normal (terminal F T K j hc z d) :=
  (normal_lengths _).comp ((discount_normal hc).comp
    (Normal.sum _ fun i _ => smul_normal (depth_normal T K j i z)))

theorem terminal_analytic {z : ℝ → Table.Map Words} (hz : AnalyticAt ℝ z 0)
    {d : ℝ → Vector F} (hd : AnalyticAt ℝ d 0) :
    AnalyticAt ℝ (fun t => terminal F T K j hc (z t) (d t)) 0 := by
  unfold terminal
  refine analytic_comp analyticAt_const (analytic_comp analyticAt_const ?_)
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin F.ends.count => ℝ) i).analyticAt
    _).comp hd).smul (depth_analytic T K j i hz)

theorem terminal_eval (z : Table.Map Words) (d : Vector F) (f : Table.Map Flow.Family)
    (p : Place) :
    terminal F T K j hc z d f p =
      ∑' n : ℕ, (1/2)^n * ((c⁻¹)^n * ∑ i, d i * depth F T K j i z f (p,n)) := by
  let A := ∑ i, d i • depth F T K j i z
  refine (lengths_eval (discount hc (A f)) p).trans (tsum_congr fun n => ?_)
  have he : A f (p,n) = ∑ i, d i * depth F T K j i z f (p,n) := by
    change Table.eval (p,n) (A f) = _
    simp only [A,_root_.sum_apply,_root_.smul_apply,map_sum,map_smul,smul_eq_mul]
    rfl
  exact congrArg (fun t : ℝ => (1/2)^n * ((c⁻¹)^n * t)) he

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
