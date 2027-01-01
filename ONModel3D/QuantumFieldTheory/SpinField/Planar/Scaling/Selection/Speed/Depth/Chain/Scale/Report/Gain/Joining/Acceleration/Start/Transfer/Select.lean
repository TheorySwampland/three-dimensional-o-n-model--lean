module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Control

/-! Borel case splits for analytic families of normal operators. The partition is fixed before the real parameter moves. -/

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

def mask (S : Set P) (h : MeasurableSet S) : Map P P :=
  N.pull id (S.indicator 1) measurable_id (measurable_one.indicator h)
    zero_le_one fun x => by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx,Pi.one_apply,abs_one]
      rw [indicator_of_notMem hx,abs_zero]
      exact zero_le_one

def select (S : Set P) (h : MeasurableSet S) (D E : Map P Q) :=
  (mask S h).comp D + (mask Sᶜ h.compl).comp E

theorem mask_normal (S : Set P) (h : MeasurableSet S) : Normal (mask S h) :=
  normal_pull measurable_id (measurable_one.indicator h) zero_le_one _

theorem select_normal {S : Set P} (h : MeasurableSet S) {D E : Map P Q}
    (hd : Normal D) (he : Normal E) : Normal (select S h D E) :=
  ((mask_normal _ h).comp hd).add ((mask_normal _ h.compl).comp he)

theorem select_eval {S : Set P} (h : MeasurableSet S) (D E : Map P Q)
    (g : Table.Map Q) (x : P) :
    select S h D E g x = if x ∈ S then D g x else E g x := by
  change S.indicator (1 : P → ℝ) x * D g x + Sᶜ.indicator (1 : P → ℝ) x * E g x = _
  by_cases hx : x ∈ S <;> simp [Set.indicator,hx]

theorem select_analytic {S : Set P} (h : MeasurableSet S) {D E : ℝ → Map P Q}
    (hd : AnalyticAt ℝ D 0) (he : AnalyticAt ℝ E 0) :
    AnalyticAt ℝ (fun t => select S h (D t) (E t)) 0 :=
  (analytic_comp analyticAt_const hd).add (analytic_comp analyticAt_const he)

theorem Normal.sub {D E : Map P Q} (hd : Normal D) (he : Normal E) :
    Normal (D-E) := by
  intro x
  rw [map_sub]
  exact (normal Q).sub_mem (hd x) (he x)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
