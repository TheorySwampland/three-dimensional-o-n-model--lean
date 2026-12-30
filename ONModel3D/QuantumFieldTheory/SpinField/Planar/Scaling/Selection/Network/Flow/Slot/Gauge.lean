module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Couple
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Read the magnetic factor and dimension directly from the two normalized point pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Critical.Interaction (Kernel)
open Mobius.Table (Kit)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space)
open Filter
open scoped Topology

variable {κ : Type} {F : Frame κ} (o : F.Tables) (η : Wide)
local notation "X" => Table.Map F.Tone

def couples (x : X) : Table.Map (Fin 2) :=
  (F.couples o F.long).sampled η (F.put o η.width x)

def factor (x : X) : ℝ := couples o η x 0 / couples o η x 1

def dimension (x : X) : ℝ := Real.log (factor o η x) / Real.log F.ratio.val

/-- The analytic factor has the magnetic value at the base table. -/
structure Gauge (Δ : ℝ) : Prop where
  analytic : AnalyticAt ℝ (factor o η) (F.slice o η.width)
  initial : factor o η (F.slice o η.width) = F.ratio.val^Δ

theorem couples_analytic : AnalyticAt ℝ (couples o η) (F.slice o η.width) := by
  exact ((F.couples o F.long).analytic_sampled η).comp_of_eq (put_analytic o η _)
    (F.put_slice o η.width)

theorem factor_formula {N : Tuning κ} (hp : F.Paid N F.bound) :
    ∀ᶠ x in 𝓝 (F.slice o η.width),
      factor o η x = value F.cost F.period_pos (F.put o η.width x) η.width (F.gaugePair F.long 0) /
        value F.cost F.period_pos (F.put o η.width x) η.width (F.gaugePair F.long 1) := by
  filter_upwards [sampled_entry η (F.couples o F.long) rfl] with x he
  let v := value F.cost F.period_pos (F.put o η.width x) η.width
  have hv (j) : couples o η x j = v (F.gaugePair F.long j) := by
    refine (he j).trans ?_
    exact (F.scale_read o (F.gaugePair F.long) .of_discrete (fun _ => 1) measurable_const
      v j (by rw [abs_one,one_mul]; exact hp.long j)).trans (one_mul _)
  exact congrArg₂ (· / ·) (hv 0) (hv 1)

variable {o} {Δ : ℝ}

theorem gauge [Fintype κ] {N : Tuning κ} {K : Kernel 2} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    (h : Realization F N K Δ k f g D)
    (hv : Steady F.cost F.period_pos o (reference K Δ k F.protect F.ratio.val)) : Gauge o η Δ := by
  have hn := Frame.couples_ne h.fit h.sound h.geometry.pair h.paid.long o
  have hc : couples o η (F.slice o η.width) =
      bounded ((F.couples o F.long).form (reference K Δ k F.protect F.ratio.val)) := by
    rw [couples,F.put_slice,Symbol.sampled_base _ rfl hv]
  constructor
  · have ha (i : Fin 2) : AnalyticAt ℝ (fun x => couples o η x i) (F.slice o η.width) :=
      ((Table.eval i).analyticAt _).comp (couples_analytic o η)
    exact (ha 0).div (ha 1) (hc.symm ▸ hn)
  · rw [factor,hc]
    have he := Frame.gauge_form h.fit h.sound h.geometry.pair h.paid.long hv hn
    rw [bounded_finite,Frame.gauge] at he
    erw [Symbol.through_form] at he
    exact he

namespace Gauge

variable {η} (h : Gauge o η Δ)
include h

theorem positive : 0 < factor o η (F.slice o η.width) :=
  h.initial.symm ▸ Real.rpow_pos_of_pos F.ratio.property _

theorem height : dimension o η (F.slice o η.width) = Δ := by
  have hB : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  rw [dimension,h.initial,Real.log_rpow F.ratio.property,
    mul_div_cancel_right₀ _ (Real.log_pos hB).ne']

theorem dimension_analytic : AnalyticAt ℝ (dimension o η) (F.slice o η.width) :=
  ((analyticAt_log h.positive).comp h.analytic).div_const (c := Real.log F.ratio.val)

theorem power : ∀ᶠ x in 𝓝 (F.slice o η.width), F.ratio.val^dimension o η x = factor o η x := by
  have hB : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  filter_upwards [h.analytic.continuousAt.eventually (lt_mem_nhds h.positive)] with x hx
  rw [Real.rpow_def_of_pos F.ratio.property,dimension,mul_div_cancel₀ _ (Real.log_pos hB).ne',
    Real.exp_log hx]

end Gauge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
