module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Late
import Mathlib.Analysis.Analytic.Constructions

/-! A microscopic launch keeps the initial products and all subsequent registered attachment layers on the same physical experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

open Metric
open Reflect.Readout (Reads)

def starts (G : Mesh Site) (R : Register Site) (S : Finset Site) :=
  S.powerset.filter (Attached (G.neighbors S (fun i => {i}))
    (G.hits S (fun i => {i}) (R.current 0)))

structure Launch {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    (T : Tilt A) (f : Test A) (s B c : ℝ) (m a : ℕ) where
  grid : Mesh Site
  register : Register Site
  parent : Site → Site
  depth : ℕ
  live : 0 < depth
  L : ℕ
  capacity : grid.Capacity L
  C : ℝ
  D : ℕ
  small : 2*L*C*s ≤ 1
  rate : exp 2 ≤ C
  cost : 2*L*C*D ≤ B
  count : ∑ j ∈ range depth, (register.stops j).card ≤ D*(a+1)
  read : Reads T.zone f
  g : Finset Site → ℂ → ℂ
  analytic : ∀ V ∈ starts grid register T.zone, AnalyticOnNhd ℂ (g V) (ball 0 s)
  more : ∀ t ∈ ball (0:ℂ) s, ∀ V ∈ starts grid register T.zone,
    Layers m depth L B c (C*‖t‖) 1
      (Joining.Precision.Partition.next register 0 (V.biUnion fun i => {parent i}))
      (observe T t f (choice T t V * sheet T t (remote T grid (register.current 0) V))) (g V t)

namespace Launch

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T : Tilt A} {f : Test A} {s B c : ℝ} {m a : ℕ}
    (x : Launch T f s B c m a)

def terms := starts x.grid x.register T.zone

def keepValue : ℂ → ℂ := ∑ V ∈ x.terms, (fun z => z^V.card) * x.g V

theorem retained_eq (t : ℂ) : x.keepValue t =
    retained x.grid T.zone (fun i => {i}) (x.register.current 0) (fun _ => t)
      (fun V => x.g V t) m 0 := by
  rw [keepValue,Finset.sum_apply,retained]
  refine sum_congr rfl fun V hv => ?_
  have he : V ⊆ T.zone := mem_powerset.mp (mem_filter.mp hv).1
  rw [Pi.mul_apply,prod_const,saved,keep,ite_eq_left (Nat.zero_le _),ite_eq_left he]

theorem smooth : DifferentiableOn ℂ x.keepValue (ball 0 s) := by
  intro z hz
  have ha : AnalyticAt ℂ x.keepValue z :=
    Finset.analyticAt_sum _ fun V hv => (analyticAt_id.pow _).mul (x.analytic V hv z hz)
  exact ha.differentiableAt.differentiableWithinAt

theorem layers [MeasurableSingletonClass A] (t : ℂ) (ht : t ∈ ball (0:ℂ) s) :
    Layers m x.depth x.L B c (x.C*‖t‖) 0 x.register (T.mean ∅ f t) (x.keepValue t) := by
  rw [x.retained_eq]
  refine start x.read x.live x.capacity (mul_le_mul_of_nonneg_right x.rate (norm_nonneg _))
    x.parent _ ?_
  exact fun V hv hV => x.more t ht V (mem_filter.mpr ⟨mem_powerset.mpr hv,hV⟩)

end Launch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
