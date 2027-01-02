module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Slot

/-! Evaluate the boundary column on the signed powers of its actual period. The column is analytic on the measured sheet even though the number of time slots is unbounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Fold.Time
open Network.Flow (Wide Frame)
open Chart.Phase (along geometric folded)
open scoped Topology _root_.Ring Classical

variable {P : Type} [Fintype P] [MeasurableSpace P]
    {r : ℕ} {τ θ : ℝ} {κ : Type} {F : Frame κ} {o : F.Tables}
    {S : F.Quantity o (P × Fin r)}

local notation "G₀" => Fin r → ℝ
local notation "W₀" => P → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ
local notation "A₀" => (Fin r → ℝ) →L[ℝ] P → ℝ

def value (h : Flat τ S) (u : Wide) (θ : ℝ) (M : M₀) (T : F.Tables) : A₀ :=
  total_field θ (ContinuousLinearMap.id ℝ _) (piece τ u) (h.map T) M (base S u T)

theorem value_sum (h : Flat τ S) (u : Wide) (T : F.Tables) (p : P)
    (ht : 0 < τ) (hθ : τ < θ) {M : M₀} (hu : IsUnit (1+M))
    (he : ∀ i, recover θ i (charges θ (1+M)) = geometric (1+M) i) :
    HasSum (fun n => Chart.Phase.folded ((test p).comp (piece τ u n (h.map T))) M n)
      ((test p).comp (value h u θ M T)) :=
  (piece_paid u ht.le hθ).period_sum (ht.trans hθ) (h.map T)
    (ContinuousLinearMap.id ℝ _) (test p) hu he (piece_sum h u T p)

theorem base_analytic (S : F.Quantity o (P × Fin r)) (u : Wide) :
    AnalyticAt ℝ (base S u) o :=
  ((Flow.matrix : Table.Map (P × Fin r) →L[ℝ] (A₀)).analyticAt _).comp (((slice _ u).analyticAt _).comp S.analytic)

theorem value_analytic (h : Flat τ S) (u : Wide) (ht : θ ∈ Set.Ioo (0:ℝ) 1)
    {M : F.Tables → (M₀)} (hm : AnalyticAt ℝ M o) (h₀ : M o = 0) :
    AnalyticAt ℝ (fun T => value h u θ (M T) T) o := by
  have hb : AnalyticAt ℝ (fun T => 1 + M T) o := analyticAt_const.add hm
  have hc := (charges_one (period_small (Fin r → ℝ) ht)).comp_of_eq hb (by rw [h₀,add_zero])
  have hk := Flow.analytic_apply
    (compose_layer h.analytic (Fold.collect θ (piece (P := P) (r := r) τ u))) hc
  exact (base_analytic S u).add
    (Chart.analytic_comp (Chart.analytic_comp (analyticAt_const
      (v := ContinuousLinearMap.id ℝ (P → ℝ))) hk) hm)

variable [DiscreteMeasurableSpace P]

def table : ((Fin r → ℝ) →L[ℝ] P → ℝ) →L[ℝ] Table.Map (Wide × (P × Fin r)) :=
  (Flow.pullback Prod.snd measurable_snd (fun _ => 1) measurable_const zero_le_one
    fun _ => (abs_one (α := ℝ)).le).comp
    (Flow.collect (fun p => Flow.entry p.1 p.2))

theorem table_apply (A : A₀) (u : Wide) (p : P) (j : Fin r) :
    table A (u,p,j) = Flow.entry p j A := by
  change 1 * Flow.collect (fun q : P × Fin r => Flow.entry q.1 q.2) A (p,j) = _
  rw [one_mul,Flow.collect_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
