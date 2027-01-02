module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last.Term
import Mathlib.Tactic.Positivity

/-! Sum the original terminal graph family on the real body and estimate
its holomorphic extension in a ball independent of the microscopic depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last

open Finset Reference Translation.Vacuum Atlas Pressure.Geometry
open Acceleration.Scalar (Hull embed test test_embed test_norm)
open Network Network.Flow
open Spherical.Projection.Registration (Model complexify)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {κ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Frame κ} {M : Model F}
    {k : ℕ} {p B R C L : ℝ}

local notation "W₀" => Spherical.Projection.Carrier.Common E
local notation "V₀" => Body n ha (Spherical.Projection.Carrier.Common E)
local notation "ρ" => (1/(n:ℝ))

set_option maxHeartbeats 510000
set_option synthInstance.maxHeartbeats 140000
variable (M : Model F) (T : Table.Map Graph) (b : ℕ) (p : ℝ) (k : ℕ)

def price (n : ℕ) (ha : 0 ≤ A) (B : ℝ) : ℝ :=
  ∑ t ∈ (blocks (contact n A ha)).families (active n A ha), B*4^t.card

def polynomial (z : Hull (V₀)) : ℂ :=
  ∑ t ∈ (blocks (contact n A ha)).families (active n A ha), term M T b p k t z

theorem price_nonneg (n : ℕ) (ha : 0 ≤ A) (h : 0 ≤ B) :
    0 ≤ price n ha B := sum_nonneg fun _ _ => by positivity

theorem analytic (z : Hull (V₀)) :
    AnalyticAt ℂ (polynomial M T b p k) z := by
  unfold polynomial
  exact analyticAt_fun_sum _ fun t _ => analytic_term M T b p k t z

private theorem constant {I : Type} (G : Gas (Finset I)) (S : Finset (Finset I)) :
    ∑ t ∈ G.families S, (if t.Nonempty then (0:ℂ) else 1) = 1 := by
  rw [sum_eq_single ∅]
  · exact ite_eq_right (not_nonempty_iff_eq_empty.mpr rfl)
  · exact fun _ _ h => ite_eq_left (ne_empty_iff_nonempty.mp h)
  intro h
  exact (h (G.mem_families.mpr ⟨empty_subset _,fun i hi =>
    (notMem_empty i hi).elim⟩)).elim

theorem bound (hb : 0 < b) (hp : 0 ≤ p) (hT : ‖T‖ ≤ B)
    {z : Hull (V₀)} (hz : ‖z‖ ≤ 1) :
    ‖polynomial M T b p k z - 1‖ ≤ price n ha B * ‖z‖ := by
  unfold polynomial price
  rw [← constant (blocks (contact n A ha)) (active n A ha),← sum_sub_distrib,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun t _ => term_bound M T b p k hb hp hT t hz)

theorem real (ht : Convolution.Symmetric M ρ T)
    (h₀ : Convolution.read M ρ T ht 1 = 1) {D : ℝ} {hb : 0 < b}
    {x : Record n ha (Spherical.Projection.Carrier.Common E)}
    (hx : Reading.Measures x hb p D k (Convolution.read M ρ T ht)) (v : V₀) :
    polynomial M T b p k (embed _ v) = (x.layer.Z v : ℂ) := by
  rw [hx.partition,Complex.ofReal_sum]
  exact sum_congr rfl fun t _ => term_real M T b p k x.width ht h₀ t v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last
end
