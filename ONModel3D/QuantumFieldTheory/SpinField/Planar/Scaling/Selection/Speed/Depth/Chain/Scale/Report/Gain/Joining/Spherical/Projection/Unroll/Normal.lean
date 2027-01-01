module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Triangular
import Mathlib.Algebra.BigOperators.Intervals

/-! Count the re-emitted columns from the original cell instead
of the parent. The inverse power cancels the compensator on
each individual term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Unroll

open Network Network.Flow Network.Flow.Slot Calibration.High
open BoundedContinuousFunction
open scoped Ring


open Critical
open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "τ" => (X.m.a*X.F.ratio.val^3)

set_option maxHeartbeats 800000
set_option maxRecDepth 3000


variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Table.Map X.F.Tone) (x : Mass X.F u) (b : Slot.Line (κ → ℝ))

def coefficient (i : ℕ) : V := (τ⁻¹)^(i+1) • Stream.feedback X v (i+1) (x,b)

def template (P : ℕ → V →L[ℝ] G) (j : ℕ) := (τ⁻¹)^(j+1) • P j

theorem emit (P : ℕ → V →L[ℝ] G) (n : ℕ) :
    Stream.emit X P v n (x,b) =
      ∑ i ∈ range n, template X P (n-1-i) (coefficient X v x b i) := by
  rw [Stream.emit,_root_.smul_apply,_root_.sum_apply,← Finset.sum_range_reflect,Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [ContinuousLinearMap.comp_apply,show n-(n-1-i) = i+1 by omega,
    template,coefficient,_root_.smul_apply,map_smul,smul_smul,← pow_add,
    show n-1-i+1+(i+1) = n+1 by omega]

def direct (n : ℕ) : E →L[ℝ] E :=
  (τ⁻¹)^(n+1) • X.m.a • X.h.advance n

theorem ordinary (n : ℕ) :
    X.arc (n+1) v x + Stream.arc X (n+1) v b =
      direct X n x + ∑ i ∈ range n, direct X (n-1-i)
        (X.c.column η (coefficient X v x b i)) := by
  rw [Stream.recurrence,emit]
  rfl

theorem normalized (n : ℕ) :
    coefficient X v x b n = (X.gram v)⁻¹ʳ
      ((τ⁻¹)^(n+1) • b (↑n+1) + exterior X.F X.h X.o v
        (X.arc (n+1) v x + Stream.arc X (n+1) v b)) := by
  have hp := mul_pos X.m.positive X.h.radius
  rw [coefficient,Stream.feedback_apply,← map_smul,smul_add,
    ← map_smul (exterior X.F X.h X.o v),smul_smul,
    ← mul_pow,inv_mul_cancel₀ hp.ne',one_pow,one_smul,Nat.cast_succ]

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
