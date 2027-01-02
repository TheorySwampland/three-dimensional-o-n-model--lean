module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Physical
import Mathlib.Tactic.Positivity

/-! Sum the phase entries in operator norm before applying a period. The full table of locations may be uncountable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network Finset
open Chart.Phase (geometric along)
open scoped Topology _root_.Ring Classical

variable {P : Type} [MeasurableSpace P] {r : ℕ} {τ θ : ℝ}

local notation "G₀" => Fin r → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ
local notation "V₀" => (Fin r → ℝ) →L[ℝ] Table.Map P

def base (P : Type) [MeasurableSpace P] (r : ℕ) (τ : ℝ) :
    Layers P r →L[ℝ] (Fin r → ℝ) →L[ℝ] Table.Map P :=
  ∑' j, phaseEntry P r τ j

theorem summable (P : Type) [MeasurableSpace P] (r : ℕ) (ht : τ ∈ Set.Ioo (0:ℝ) 1) :
    Summable (phaseEntry P r τ) := by
  have h : Summable (fun j : ℤ => (r:ℝ) * τ^j.natAbs) := by
    have hp := (summable_geometric_of_lt_one ht.1.le ht.2).mul_left (r:ℝ)
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using hp
  exact Summable.of_norm_bounded (f := phaseEntry P r τ) h (phaseEntry_bound P r ht.1.le)

theorem base_sum (ht : τ ∈ Set.Ioo (0:ℝ) 1) (L : Layers P r) (p : P) :
    HasSum (fun j => (Table.eval p).comp (phaseEntry P r τ j L))
      ((Table.eval p).comp (base P r τ L)) := by
  have h := (ContinuousLinearMap.apply ℝ (V₀) L).hasSum (summable P r ht).hasSum
  exact (ContinuousLinearMap.compL ℝ (G₀) (Table.Map P) ℝ (Table.eval p)).hasSum h

def evaluate (τ θ : ℝ) (L : Layers P r) (M : M₀) : V₀ :=
  total_field θ (ContinuousLinearMap.id ℝ _) (phaseEntry P r τ) L M (base P r τ L)

theorem evaluate_sum (ht : τ ∈ Set.Ioo (0:ℝ) 1) (hθ : τ < θ) (L : Layers P r)
    {M : M₀} (hu : IsUnit (1+M))
    (he : ∀ i, recover θ i (charges θ (1+M)) = geometric (1+M) i)
    (x : G₀) (p : P) :
    HasSum (fun j => phaseEntry P r τ j L (along (1+M) j x) p)
      (evaluate τ θ L M x p) :=
  (ContinuousLinearMap.apply ℝ ℝ x).hasSum
    ((weighted_slices P r ht.1.le hθ).period_sum (ht.1.trans hθ) L
      (ContinuousLinearMap.id ℝ _) (Table.eval p) hu he (base_sum ht L p))

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {o : H} {L : H → Layers P r}

theorem evaluate_analytic (τ : ℝ) (ht : θ ∈ Set.Ioo (0:ℝ) 1)
    (hL : AnalyticAt ℝ L o) {M : H → (M₀)} (hm : AnalyticAt ℝ M o) (h₀ : M o = 0) :
    AnalyticAt ℝ (fun z => evaluate τ θ (L z) (M z)) o := by
  have hb : AnalyticAt ℝ (fun z => 1 + M z) o := analyticAt_const.add hm
  have hc := (charges_one (period_small (Fin r → ℝ) ht)).comp_of_eq hb (by rw [h₀,add_zero])
  have hk := Flow.analytic_apply (compose_layer hL (Fold.collect θ (phaseEntry P r τ))) hc
  exact (compose_layer hL (base P r τ)).add
    (Chart.analytic_comp (Chart.analytic_comp (analyticAt_const
      (v := ContinuousLinearMap.id ℝ (Table.Map P))) hk) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
