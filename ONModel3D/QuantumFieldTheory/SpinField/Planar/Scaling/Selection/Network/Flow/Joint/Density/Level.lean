module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Display

/-! Expand one level of a marked column in the actual inner words,
with the geometric compensation of the insertion at that level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Filter
open Slot (Room Placement)
open scoped Topology

variable {κ τ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Fintype ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable τ N r o V) {u : Wide} {q : ℝ}
    (h : Room F q u (F.ratio.val^3)) (p : Placement F q)
    (S : (τ → ℝ) →L[ℝ] κ → ℝ) (x : (ι → ℝ) → Table.Map F.Tone)

def level (O : Family) (n : ℕ) (z : ι → ℝ) :=
  (Mark.observe h o x O z).comp ((h.advance n).comp
    ((p.column u).comp (Change.lift s u S (x z))))

variable {x} (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

include hx h₀ in
theorem level_analytic (O : Family) (n : ℕ) : AnalyticAt ℝ (level s h p S x O n) 0 :=
  Chart.analytic_comp ((Slot.pairing_analytic h.fit.one h.upper u O o _).comp hx)
    (Chart.analytic_comp analyticAt_const
      (Chart.analytic_comp analyticAt_const ((Change.lift_analytic s u S).comp_of_eq hx h₀)))

variable {s S}

include hx h₀ in
set_option maxHeartbeats 600000 in
theorem level_real (hS : s.spread = Frame.array S) (O : Family) (n : ℕ) (j : Fin r) :
    ∀ᶠ z in 𝓝 0, level s h p S x O n z (Pi.single j 1) =
      ∑ k, (F.ratio.val^3)^(n+1) * chart o u x z (join O (Slot.arm F n (F.lowWord k))) *
        scalar o u x (F.charge s.column rfl) (k,j) z := by
  have ht := hx.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [ht.eventually (charge_form u hS)] with z hz
  rw [level,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,p.column_apply]
  simp only [scalar,chart,sheet,hz,map_sum,map_smul,h.advance_point,smul_eq_mul,
    Mark.observe,Slot.pairing_point,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
