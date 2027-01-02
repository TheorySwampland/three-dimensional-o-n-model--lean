module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Advance the stored length by one. Removing exactly one length discount preserves the same signed-clock estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning)
open Meet.Resolvent (Sequence)
open PowerSeries (C)
open scoped Classical Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {o : F.Tables} {u : Wide}

open Line (fee)
open Move
open PowerSeries (coeff)

def nextLength (b : ℝ) : Table.Map (Line.Index Unit) →L[ℝ] Table.Map (Line.Index Unit) :=
  Flow.pullback (fun e => (e.1,(),e.2.2+1)) .of_discrete
    (fun _ => b) measurable_const (abs_nonneg b) fun _ => le_rfl

theorem nextLength_apply (b : ℝ) (A : Table.Map (Line.Index Unit)) (a : ℤ) (j : ℕ) :
    nextLength b A (a,(),j) = b * A (a,(),j+1) := rfl

theorem next_price {σ : ℝ} (hσ : 0 < σ) (ρ b : ℝ) (a : ℤ) (j : ℕ) (t : ℝ) :
    b/σ * (fee ρ σ a (j+1) * t) = fee ρ σ a j * (b*t) := by
  rw [fee,fee,pow_succ,div_eq_mul_inv]
  calc
    _ = (σ⁻¹ * σ) * (ρ^a.natAbs * σ^j * (b*t)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hσ.ne',one_mul]

theorem next_trace (o : F.Tables) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (q : Family ℕ X (Table.Map F.Tone))
    (b : ℤ) (s n : ℕ) (x : X) (a : ℤ) (j : ℕ) :
    C F.ratio.val * trace o u R q b 0 s n x a () (j+1) =
      trace o u R q b 1 s n x a () j := by
  rw [trace_apply,trace_apply,Nat.add_zero,← mul_assoc,← map_mul,pow_succ,mul_inv,
    mul_left_comm,mul_inv_cancel₀ F.ratio.property.ne',mul_one]

variable {v : Family ℕ X X} {b : ℤ} {A B : Table.Map F.Tone → Table.Map (Unit × ℕ)}
    {c : Table.Map F.Tone}

theorem successor (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (hc : Tendsto (fun s => origin (q s)) l (𝓝 c))
    (h : Line.Record l w v q A (trace o u R q b 0))
    (he : ∀ᶠ z in 𝓝 c, ∀ j, F.ratio.val * A z ((),j+1) = B z ((),j)) :
    Line.Record l w v q B (trace o u R q b 1) := by
  intro ρ σ hρ hσ
  obtain ⟨U,Z,hU,hZ,hm,hr⟩ := h hρ hσ
  let M := nextLength (F.ratio.val/σ)
  refine ⟨_,_,bounded_linear M hU,
    Line.local_evaluation (Line.linear M hZ) hw hq hc ?_,read_modulo M hw hm,?_⟩
  · filter_upwards [he] with z hz
    refine Table.ext fun ⟨a,_,j⟩ => ?_
    unfold M
    rw [nextLength_apply,Line.lift_apply,next_price hσ.1,Line.lift_apply,hz]
  intro T
  filter_upwards [hw.large,hr (T+1)] with s hs hr' n i hi x a p j ha hj
  cases p
  change nextLength (F.ratio.val/σ) (U s i (fun _ => x)) (a,(),j) = _
  rw [nextLength_apply]
  refine (congrArg (F.ratio.val/σ * ·) (hr' n i hi x a () (j+1) (by linarith only [hs,ha])
    (by rw [Nat.cast_add,Nat.cast_one]; linarith only [hs,hj]))).trans ?_
  rw [next_price hσ.1,← PowerSeries.coeff_C_mul,next_trace]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
